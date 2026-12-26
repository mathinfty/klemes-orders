"""Replay a complete source file and audit Lean's own #print axioms output.

With the Lean toolchain and Mathlib installed via Lake:
    python verify.py --core
    python verify.py
Alternatively pass --cache with a prepared offline toolchain directory.
Verification never opens the network directly.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
MATHLIB = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CORE = {"KL.klemes_equivalence", "KL.klemes_explicit", "KL.klemes_original",
        "KL.RespectsMoves.of_L", "KL.generated_order", "KL.FOrder_of_L", "KL.L_of_FOrder"}
FULL = {"KL.exact_sampling_criterion", "KL.exact_probability_criterion",
        "KL.InfL_iff_InfF", "KL.occupancy_schedule", "KL.Rational.check_iff_FOrder",
        "KL.no_finite_prob_scores_strict", "KL.no_finite_scores_strict",
        "KL.sharp_sampling_two", "KL.probability_sampling_three",
        "KL.uniform_window_near", "KL.positive_involutive_schedule", "KL.lower_cost_explicit"}


def check_env(cache):
    env = os.environ.copy()
    lean_dir = ROOT / "lean"
    if cache:
        cache = cache.expanduser().resolve()
        bin_dir = cache / "lean-4.24.0-linux" / "bin"
        env["PATH"] = str(bin_dir) + os.pathsep + env["PATH"]
        paths = (cache / "leanpath").read_text().strip().split(os.pathsep)
        if any(not Path(p).is_absolute() or cache not in Path(p).resolve().parents for p in paths):
            raise RuntimeError("Dependency path contains an unexpected directory")
        env["LEAN_PATH"] = os.pathsep.join(paths)
        ml = cache / "mathlib4"
        cmd = [str(bin_dir / "lean")]
    else:
        env.pop("LEAN_PATH", None)
        ml = lean_dir / ".lake" / "packages" / "mathlib"
        cmd = ["lake", "env", "lean"]
    if not ml.is_dir():
        raise RuntimeError("Set up Mathlib first. See README.md.")
    rev = subprocess.check_output(["git", "-C", str(ml), "rev-parse", "HEAD"],
                                  text=True).strip()
    if rev != MATHLIB:
        raise RuntimeError("Unexpected Mathlib revision " + rev)
    ver = subprocess.check_output(cmd + ["--version"], cwd=lean_dir, env=env,
                                  text=True).strip()
    if "version 4.24.0," not in ver:
        raise RuntimeError("Unexpected compiler " + ver)
    return env, cmd, ver


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cache", type=Path)
    targets = ap.add_mutually_exclusive_group()
    for name in ("core","counter","nesting","paths","fixed","smooth","regularity"):
        targets.add_argument("--" + name, action="store_true")
    targets.add_argument("--all", action="store_true")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--out", type=Path, default=ROOT/"audit")
    args = ap.parse_args()
    if args.all:
        for option in (["--core"], [], ["--counter"], ["--nesting"], ["--paths"], ["--fixed"], ["--smooth"], ["--regularity"]):
            cmd = [sys.executable, str(ROOT/"verify.py"), "--jobs", str(args.jobs), "--out", str(args.out)] + option
            if args.cache:
                cmd += ["--cache", str(args.cache)]
            if subprocess.call(cmd):
                return 1
        return 0
    src = ROOT/"lean"/("KlemesRegularity.lean" if args.regularity else "KlemesSmooth.lean" if args.smooth else "KlemesFixed.lean" if args.fixed else "KlemesNesting.lean" if args.nesting else "KlemesPaths.lean" if args.paths else "KlemesCounterexamples.lean" if args.counter else "KlemesCore.lean" if args.core else "KlemesOrders.lean")
    args.out.mkdir(parents=True,exist_ok=True)
    report = args.out/(src.stem+".log")
    data = src.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    s = data.decode("utf8")
    imports = re.findall(r"^import (\S+)",s,re.M)
    if not imports or not all(m.startswith("Mathlib.") for m in imports):
        raise RuntimeError("Unexpected import")
    if re.search(r"\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|implemented_by|extern)\b",s):
        raise RuntimeError("Unexpected token")
    env, command, version = check_env(args.cache)
    opts = [f"-j{args.jobs}", "-t0", src.name]
    header = (f"{version}\nMathlib {MATHLIB}\n"
              f"Command: lean {' '.join(opts)}\n"
              f"Source SHA256: {digest}\n"
              f"Source: {len(s.splitlines())} lines; {len(imports)} direct Mathlib imports\n")
    print(header,flush=True)
    start = time.monotonic()
    with report.open("w", encoding="utf8",newline="\n") as log:
        log.write(header+"\n")
        log.flush()
        result = subprocess.run(command+opts,cwd=src.parent,env=env,stdout=log,
                                stderr=subprocess.STDOUT,check=False)
    elapsed = time.monotonic()-start
    output = report.read_text(encoding="utf8")
    failures = []
    if result.returncode:
        failures.append(f"Compiler exit code {result.returncode}")
    if src.read_bytes() != data:
        failures.append("Source changed during compilation")
    if re.search(r"error:|warning:|sorryAx|Lean\.ofReduceBool|^panic",output,re.M):
        failures.append("Unexpected compiler diagnostic or axiom")
    checked = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",output):
        checked[name] = {a.strip() for a in axioms.split(",") if a.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms",output):
        checked[name] = set()
    for name, axioms in checked.items():
        if not axioms <= ALLOWED:
            failures.append(f"Unexpected dependency {name}: {axioms-ALLOWED}")
    expected = CORE if args.core else CORE | FULL
    if args.counter:
        expected = {"Klemes.counterexample", "Klemes.Pair.family", "Klemes.pair_counterexample",
                    "KlemesGradient.negative_det", "KlemesGradient.counterexample",
                    "Klemes.smooth_pair_counterexample","Klemes.Pair.smooth_family"}
    if args.smooth:
        expected = {"KL.smooth_logarithmic_path", "KL.smooth_coefficient_path", "KL.root_arc",
                    "KL.L_iff_short_chain","KL.short_chain_equal_sum","KL.short_chain_of_L",
                    "KL.smooth_monotone_path", "KL.Smooth.rich",
                    "KL.exact_zero_chain","KL.exact_probability_chain"}
    if args.regularity:
        expected = {"KL.half_holder_path","KL.square_path_sharp",
                    "KL.single_path_sharp_quadRank","KL.single_path_sharp_firstRank",
                    "KL.Square.travel_of_L","KL.Matched.sorted"}
    if args.fixed:
        expected = {"KL.Section.fixed_disconnected", "KL.Section.fixed_no_path",
                    "KL.Quartic.fixed_three_no_path", "KL.Fold.fixed_eight_no_path",
                    "KL.Thirteen.obstruction", "KL.Section.Example.stable"}
    if args.nesting:
        expected = {"KL.two_even_implies_one", "KL.two_implies_one", "KL.two_even_finite",
                    "KL.one_not_two","KL.smaller_not_larger","KL.smaller_not_larger_dim"}
    if args.paths:
        expected = {"KL.holder_path", "KL.affine_path_bound", "KL.rank_exponent_sharp", "KL.continuous_path_rank",
                    "KL.optimal_cubic_constant", "KL.cubic_firstRank_bound", "KL.optimal_product_constant",
                    "KL.optimal_upward_constant", "KL.optimal_downward_constant",
                    "KL.optimal_product_upward_constant", "KL.optimal_product_downward_constant"}
    if not expected <= checked.keys():
        failures.append("Missing reports: "+str(sorted(expected - checked.keys())))
    if len(re.findall(r"^#print axioms ",s,re.M)) != len(checked):
        failures.append("Check number of #print axioms outputs")
    footer = (f"\nLean exit code: {result.returncode}\nDistinct axiom reports: {len(checked)}\n"
              f"Wall time in seconds: {elapsed:.2f}\n"+
              ("\n".join(failures)+"\nFAIL\n" if failures else "PASS\n"))
    with report.open("a",encoding="utf8",newline="\n") as log:
        log.write(footer)
    print(footer)
    return int(bool(failures))

if __name__ == "__main__":
    sys.exit(main())
