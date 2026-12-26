# The Klemeš orders

[English paper](output/pdf/Klemes-orders.en.pdf) · [Main theorem in Lean](lean/KlemesCore.lean#L2630) · [Verification logs](audit)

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

## Guide to the results

| Question | Statement in Lean |
| --- | --- |
| Thresholds versus coefficients | [KL.klemes_equivalence](lean/KlemesCore.lean#L2451) |
| Original definitions, expanded on both sides | [KL.klemes_original](lean/KlemesCore.lean#L2630) |
| Which closed preorder do the four changes generate? | [KL.generated_order](lean/KlemesCore.lean#L2536) |
| Sequences with possibly infinite sums | [KL.InfL_iff_InfF](lean/KlemesOrders.lean#L3681) |
| Which pairs of degrees and truncations suffice? | [Nonnegative vectors](lean/KlemesOrders.lean#L5597) and [probability vectors](lean/KlemesOrders.lean#L7465) |
| Finite rational test | [KL.Rational.check_iff_FOrder](lean/KlemesOrders.lean#L8000) |
| Obstruction to a fixed finite list of scalar scores | [Positive triples](lean/KlemesOrders.lean#L8312) and [probability vectors](lean/KlemesOrders.lean#L8650) |
| Comparison between two truncation orders | [Order two implies order one, even degrees suffice](lean/KlemesNesting.lean#L4581) and [failure from smaller to larger](lean/KlemesNesting.lean#L4879) |
| Continuous interpolation in the full order | [Monotone paths](lean/KlemesPaths.lean#L3220) and [Hölder parametrization](lean/KlemesPaths.lean#L3764) |
| Sharp uniform constants in the cubic inequalities | [Quadratic rank](lean/KlemesPaths.lean#L5112) and [product rank](lean/KlemesPaths.lean#L6897) |
| The general path question and the gradient question | [A pair of functions](lean/KlemesCounterexamples.lean#L619) and [a negative minor](lean/KlemesCounterexamples.lean#L771) |

For example, if $x,y$ are sorted in nonincreasing order, lie in $[0,M]^n$ and satisfy the equivalent comparisons, let $Q_M(x)=M\sum_i x_i-\tfrac14\sum_i x_i^2$. Then

$$
|x_i-y_i|^3\le24 M\bigl(Q_M(y)-Q_M(x)\bigr).
$$

The constant is optimal uniformly in the dimension, even over strictly positive pairs with both equal sums and equal products. In the path result, a bound for the total mass of $y$ gives a common coordinate bound along the path.

The general path counterexample concerns [Conjecture 16 on p. 36](https://arxiv.org/pdf/0806.2686#page=36). Its functions are distinct from the threshold family. The results for individual truncations leave open the full higher-to-lower question in [Remark (b)(iv)](https://arxiv.org/pdf/1002.3938#page=8).

## Replaying the formal proofs

Install Lean through [elan](https://github.com/leanprover/elan). From the repository root, use the pinned Lean 4.24.0 toolchain and Mathlib revision in [lakefile.toml](lean/lakefile.toml).

~~~sh
cd lean
lake update
lake exe cache get
cd ..
python3 verify.py --core
~~~

The core file is sufficient for the original conjecture. Each source is self-contained over Mathlib and is checked separately. Several contain the same foundational declarations. Avoid importing multiple files into one Lean module.

| Command | File |
| --- | --- |
| `python3 verify.py --core` | [KlemesCore.lean](lean/KlemesCore.lean) |
| `python3 verify.py` | [KlemesOrders.lean](lean/KlemesOrders.lean) |
| `python3 verify.py --nesting` | [KlemesNesting.lean](lean/KlemesNesting.lean) |
| `python3 verify.py --paths` | [KlemesPaths.lean](lean/KlemesPaths.lean) |
| `python3 verify.py --counter` | [KlemesCounterexamples.lean](lean/KlemesCounterexamples.lean) |

Use `python3 verify.py --all` for the complete set. To check one file directly, run `lake env lean -j2 -t0 KlemesCore.lean` inside the lean directory. The verification script checks the compiler and dependency versions, the file digest, the exit status and every printed axiom dependency. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Checked logs are included with each source.

## Exact rational comparisons

The formal algorithm and proof are in [KlemesOrders.lean](lean/KlemesOrders.lean#L8000). A separate Python implementation uses standard-library rational arithmetic.

~~~sh
python3 examples/compare.py 15 2 2 --to 9 9 1
python3 examples/compare.py 6 6 1 --to 9 2 2
python3 examples/test_compare.py
~~~

The first comparison holds. The second fails at $t=3$, even though the vectors have equal sums and products. The test chooses thresholds using both input vectors. The impossibility result for finitely many fixed scalar scores is compatible with this adaptive test.

## Scope

The manuscripts are research preprints. The formal checks apply to the statements in the Lean sources. Priority, the interpretation of previous work and the exposition remain subject to independent review.
