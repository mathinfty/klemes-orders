# The Klemeš orders

**Zhijun Yin**

| Paper | Manuscript | Lean proof |
| --- | --- | --- |
| Coefficientwise comparison of products of truncated exponentials | [PDF](papers/coefficientwise-comparison.pdf) · [LaTeX](papers/coefficientwise-comparison.tex) | [Main theorem](lean/KlemesCore.lean#L2630) · [Declaration index](Comparison.md) |
| Smooth monotone paths and sharp cubic estimates for the Klemeš order | [PDF](papers/smooth-monotone-paths.pdf) · [LaTeX](papers/smooth-monotone-paths.tex) | [Smooth paths](lean/KlemesSmooth.lean#L4166) · [Declaration index](Paths.md) |

## Coefficientwise comparison

For a finite vector $x$ of nonnegative reals put

$$
F_{k,r}(x)=[z^k]\prod_i \left(\sum_{j=0}^r \frac{(x_i z)^j}{j!}\right),\qquad
\Psi_x(t)=\sum_i\begin{cases}
 x_i & x_i\le t,\\
 t(1+\log(x_i/t)) & x_i>t.
\end{cases}
$$

**Theorem.** The following comparisons are equivalent, including for vectors with zeros, repeated entries or unequal total masses.

$$
\left(\forall\,t>0,\ \Psi_x(t)\le\Psi_y(t)\right)
\quad\Longleftrightarrow\quad
\left(\forall\,k,r\ge1,\ F_{k,r}(x)\le F_{k,r}(y)\right).
$$

Here $k,r$ are integers. In particular, the forward implication resolves the converse asked in [Klemeš, §6](https://arxiv.org/pdf/0806.2686#page=28). The reverse implication is his Theorem 9. The original integral and multi-index formulations appear in [equations (2)–(4)](https://arxiv.org/pdf/0806.2686#page=3) and [equations (11)–(13)](https://arxiv.org/pdf/0806.2686#page=7). See also the [later discussion following (14)](https://arxiv.org/pdf/1002.3938#page=18).

The proof uses four elementary changes of coordinates. Each preserves the coefficient inequalities. Under the upper constraints $\Psi_z\le\Psi_y$, first maximize the total mass of an attainable $z$, then minimize its sum of squares. A comparison lemma for the thresholds forces $z$ to contain a largest entry of $y$. Cancelling that entry reduces the dimension. No differentiable interpolation hypothesis is needed.

## Smooth interpolation

For the logarithmic family in [Klemeš, Example 1(a)](https://arxiv.org/pdf/0806.2686#page=36), every comparable pair of sorted nonnegative vectors admits a smooth monotone path. There is a [finite construction](lean/KlemesSmooth.lean#L2838) with at most $2n-2$ moves for $n\ge 2$ and at most one move in dimension one. With the quadratic rank affine in time and the parameter at least the terminal sum, every monotone path satisfies a sharp cubic estimate. One can also [choose a path of Hölder exponent one half](lean/KlemesRegularity.lean#L6395).

For the general family in [Conjecture 16](https://arxiv.org/pdf/0806.2686#page=36), a [pair of smooth functions in the plane](lean/KlemesCounterexamples.lean#L750) rules out even a continuously differentiable monotone path. The example still admits a Lipschitz path. A separate [negative gradient minor](lean/KlemesCounterexamples.lean#L918) concerns Example 3.

## Individual truncations

The full coefficient order imposes every truncation simultaneously. A single fixed truncation gives a different problem.

* [KlemesNesting](lean/KlemesNesting.lean#L4581) proves that the even-degree tests at truncation two imply the tests at truncation one. The [converse from a smaller to a larger truncation](lean/KlemesNesting.lean#L4879) fails in general. The full higher-to-lower question in [Remark (b)(iv)](https://arxiv.org/pdf/1002.3938#page=8) remains open here.
* [KlemesFixed](lean/KlemesFixed.lean#L6402) gives disconnected intervals and [obstructions to continuous interpolation](lean/KlemesFixed.lean#L6412) for truncation three in dimensions at least four and for truncations eight and thirteen in dimensions at least three.

## Verification

Each proof file is self-contained apart from Mathlib. Check the files separately, since some declarations are shared. The project pins Lean 4.24.0 and Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. With [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later installed, run

```sh
cd lean
lake exe cache get
cd ..
python3 -B verify.py --all --jobs 1
python3 -B replay.py --jobs 1
```

To check only the coefficient conjecture, replace the last two commands with

```sh
python3 -B verify.py --core --jobs 1
python3 -B replay.py KlemesCore --jobs 1
```

The first script checks each Lean source at trust level zero and audits every reported axiom dependency. The second recompiles each file and [replays its declarations](check/Replay.lean) in a new environment using the Lean kernel. The [reports](audit) list only `propext`, `Classical.choice` and `Quot.sound`. Before regenerating the reports, check the distributed files with `sha256sum -c SHA256SUMS`.

Run `python3 -B examples/test_compare.py` for exact rational comparisons. The [comparison guide](Comparison.md#rational-examples) gives two short examples.

Both papers are preprints. To typeset either paper, run pdfLaTeX three times on its source in the papers directory. The formal checks establish the Lean statements. Priority, interpretation and exposition remain subject to independent review.
