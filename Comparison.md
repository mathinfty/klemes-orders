# Formal proofs for *Coefficientwise comparison of products of truncated exponentials*

The [short file](lean/KlemesCore.lean) proves the equivalence of the two orders. For the expanded statement with the original integral and multi-index expressions, start at [KL.klemes_original](lean/KlemesCore.lean#L2630). The [full file](lean/KlemesOrders.lean) includes the foundational arguments and proves the extensions. Each file imports only Mathlib. Check them separately because they share declarations.

[Verification instructions](README.md#verification) · [Reports](audit)

## Guide to the formal statements

| Subject | Lean declaration |
| --- | --- |
| Lists of arbitrary lengths | [`KL.L_iff_FOrder`](lean/KlemesCore.lean#L2413) |
| Thresholds and coefficients | [KL.klemes_equivalence](lean/KlemesCore.lean#L2451) |
| Integral and multi-index formulations | [KL.klemes_original](lean/KlemesCore.lean#L2630) |
| Four admissible changes | [KL.RespectsMoves.of_L](lean/KlemesCore.lean#L2056) |
| Minimal closed preorder | [KL.generated_order](lean/KlemesCore.lean#L2536) |
| Finite criterion over the reals | [`KL.Cell.L_iff_test`](lean/KlemesOrders.lean#L6022) |
| Checking the domain of the rational test | [`KL.Rational.guarded_spec`](lean/KlemesOrders.lean#L8020) |
| Exact test with rational arithmetic | [KL.Rational.check_iff_FOrder](lean/KlemesOrders.lean#L8016) |
| Finite scores on positive triples | [KL.no_finite_scores_strict](lean/KlemesOrders.lean#L8328) |
| Finite scores on the simplex | [KL.no_finite_prob_scores_strict](lean/KlemesOrders.lean#L8666) |
| Nonnegative sequences | [KL.InfL_iff_InfF](lean/KlemesOrders.lean#L3681) |
| Uniform exponential gap | [KL.uniform_exponential_gap](lean/KlemesOrders.lean#L3631) |
| Gap on a window of slopes | [KL.uniform_window_near](lean/KlemesOrders.lean#L8855) |
| Sufficiency of dense slopes | [KL.robust_sampling](lean/KlemesOrders.lean#L3915) |
| One degree per truncation | [KL.positive_involutive_schedule](lean/KlemesOrders.lean#L8780) |
| Lower estimate for a coefficient | [KL.lower_cost_explicit](lean/KlemesOrders.lean#L4611) |
| Sharp sampling in dimension at least three | [KL.exact_sampling_criterion](lean/KlemesOrders.lean#L5613) |
| Weighted occupancy counts | [KL.boundedWords_eq](lean/KlemesOrders.lean#L4114) |
| Order for multinomial maxima | [KL.maxLoad_order_iff](lean/KlemesOrders.lean#L4203) |
| Sharp sampling on the simplex in dimension at least four | [KL.exact_probability_criterion](lean/KlemesOrders.lean#L7481) |
| Pairs | [KL.sharp_sampling_two](lean/KlemesOrders.lean#L5829) |
| Probability triples | [KL.probability_sampling_three](lean/KlemesOrders.lean#L7862) |

## Rational examples

The Lean entry point `KL.Rational.guarded` returns `none` on inputs containing a negative entry. The [worked example](lean/KlemesOrders.lean#L8069) is checked in both directions.

~~~sh
python3 -B examples/compare.py 9 2 2 --to 6 6 1
python3 -B examples/compare.py 6 6 1 --to 9 2 2
python3 -B examples/test_compare.py
~~~

The first comparison holds. The reverse fails at threshold 3, despite equality of the sums and products. The Python version is a convenience implementation using exact fractions. The correctness proof applies to the Lean procedure.
