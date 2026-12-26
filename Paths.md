# Formal proofs for *Smooth monotone paths and sharp cubic estimates for the Klemeš order*

The [main path statement](lean/KlemesSmooth.lean#L2816) uses the logarithmic order alone. The [expanded statement](lean/KlemesSmooth.lean#L4166) spells out the tests, treats sorted nonnegative inputs and gives a single smooth path monotone for all coefficients. The [planar counterexample](lean/KlemesCounterexamples.lean#L750) treats general families. It rules out even a continuously differentiable path in the whole plane along which just one of the functions is nondecreasing.

[Verification instructions](README.md#verification) · [Reports](audit)

## Guide to the statements

| Result | Lean declarations |
| --- | --- |
| Smooth interpolation | [`KL.smooth_monotone_path`](lean/KlemesSmooth.lean#L2816), [`KL.smooth_logarithmic_path`](lean/KlemesSmooth.lean#L4166) |
| Repeated root and sorting | [`KL.root_arc`](lean/KlemesSmooth.lean#L1373), [`KL.Smooth.Arc.stable`](lean/KlemesSmooth.lean#L578) |
| Finite generation and move bounds | [`KL.L_iff_short_chain`](lean/KlemesSmooth.lean#L2838), [`KL.short_chain_of_L`](lean/KlemesSmooth.lean#L2696), [`KL.short_chain_equal_sum`](lean/KlemesSmooth.lean#L2672) |
| Lower bounds | [`KL.exact_zero_chain`](lean/KlemesSmooth.lean#L4324), [`KL.exact_probability_chain`](lean/KlemesSmooth.lean#L4355) |
| Primitive and slope estimate | [`KL.area_high`](lean/KlemesPaths.lean#L3316), [`KL.area_deriv`](lean/KlemesPaths.lean#L3333), [`KL.gap_slope_lower`](lean/KlemesPaths.lean#L3458) |
| Quadratic rank | [`KL.cubic_rank_bound`](lean/KlemesPaths.lean#L3736), [`KL.quadRank_lt`](lean/KlemesPaths.lean#L3783) |
| Product rank | [`KL.quadRank_le_firstRank`](lean/KlemesPaths.lean#L5255), [`KL.cubic_firstRank_bound`](lean/KlemesPaths.lean#L5280) |
| Affine parameterizations | [`KL.continuous_path_by_rank`](lean/KlemesPaths.lean#L3189), [`KL.continuous_path_rank`](lean/KlemesPaths.lean#L3209), [`KL.holder_path`](lean/KlemesPaths.lean#L3795), [`KL.affine_path_bound`](lean/KlemesPaths.lean#L7454) |
| Cubic asymptotics | [`KL.Sharp.asymptotic`](lean/KlemesPaths.lean#L4965), [`KL.Sharp.upward_asymptotic`](lean/KlemesPaths.lean#L4981), [`KL.Sharp.choose_k`](lean/KlemesPaths.lean#L5059), [`KL.Sharp.choose_gap`](lean/KlemesPaths.lean#L5082), [`KL.Upward.choose`](lean/KlemesPaths.lean#L7067) |
| Sharpness for the quadratic rank | [`KL.cubic_counterexample_equal_product`](lean/KlemesPaths.lean#L5146), [`KL.optimal_cubic_constant`](lean/KlemesPaths.lean#L5173) |
| Sharpness for the product rank | [`KL.product_counterexample`](lean/KlemesPaths.lean#L6967), [`KL.optimal_product_constant`](lean/KlemesPaths.lean#L6979) |
| Directional bounds for the quadratic rank | [`KL.optimal_upward_constant`](lean/KlemesPaths.lean#L7331), [`KL.optimal_downward_constant`](lean/KlemesPaths.lean#L7351) |
| Directional bounds for the product rank | [`KL.optimal_product_upward_constant`](lean/KlemesPaths.lean#L7381), [`KL.optimal_product_downward_constant`](lean/KlemesPaths.lean#L7402) |
| Increasing-coordinate examples | [`KL.cubic_upward_counterexample`](lean/KlemesPaths.lean#L7281), [`KL.product_upward_counterexample`](lean/KlemesPaths.lean#L7296) |
| Exponent for both ranks | [`KL.rank_exponent_sharp`](lean/KlemesPaths.lean#L4483) |
| Choice of a path | [`KL.half_holder_path`](lean/KlemesRegularity.lean#L6395), [`KL.square_path_sharp`](lean/KlemesRegularity.lean#L6504) |
| A fixed path for either rank | [`KL.single_path_sharp_quadRank`](lean/KlemesRegularity.lean#L7568), [`KL.single_path_sharp_firstRank`](lean/KlemesRegularity.lean#L7584) |
| General path conjecture | [`Klemes.smooth_pair_counterexample`](lean/KlemesCounterexamples.lean#L750) |
| Gradient minor in Example 3 | [`KlemesGradient.negative_det`](lean/KlemesCounterexamples.lean#L918) |

The final row gives a separate observation on [Example 3 in Klemeš's paper](https://arxiv.org/pdf/0806.2686#page=37). For cutoff 3 and degrees 7, 8 and 9, the gradient matrix at (3, 2, 1) has determinant −1/4. This calculation is independent of the counterexample to Conjecture 16.
