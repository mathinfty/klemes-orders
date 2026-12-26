/-
Counterexamples to the general path assertion and the gradient test. Lean 4.24.0.
Self-contained project source. No project .olean files are imported.
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Real.Basic

/- ======== 01   Klemes ======== -/

/-
A counterexample to Ivo Klemeš, arXiv:0806.2686, Conjecture 16.
We use n=2 and a singleton ordered family. Its gradient matrix has
one row, so total nonnegativity means both partial derivatives are
nonnegative. The two endpoints are in the interior of the sorted cone.
-/

noncomputable section
namespace Klemes
open Set Filter Topology
open scoped NNReal ContDiff

-- Positive summable masses at every rational number.
structure Mass where
  w : ℚ → ℝ
  pos : ∀ r, 0 < w r
  summ : Summable w
  small : ∑' r, w r < 1

theorem mass_exists : Nonempty Mass := by
  obtain ⟨w, hp, c, hs, hc⟩ :=
    NNReal.exists_pos_sum_of_countable (ε := 1) one_ne_zero ℚ
  have h : HasSum (fun i => (w i : ℝ)) (c : ℝ) := NNReal.hasSum_coe.mpr hs
  exact ⟨⟨fun i => (w i : ℝ), fun i => by exact_mod_cast hp i, h.summable,
      by rw [h.tsum_eq]; exact_mod_cast hc⟩⟩

variable (m : Mass)

def hinge (r : ℚ) (x : ℝ) := max (x - (r : ℝ)) 0 - max (3 - (r : ℝ)) 0

def ridge (x : ℝ) := 2 - ∑' r, m.w r * hinge r x

lemma hinge_dist (r : ℚ) (x y : ℝ) :
    |hinge r x - hinge r y| ≤ |x-y| := by
  have h₁ := le_abs_self (x-y)
  have h₂ := neg_le_abs (x-y)
  unfold hinge
  rw [sub_sub_sub_cancel_right]
  simp only [max_def]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma hinge_summable (x : ℝ) : Summable (fun r => m.w r * hinge r x) := by
  apply Summable.of_norm_bounded (m.summ.mul_right |x-3|)
  intro r
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (m.pos r)]
  exact mul_le_mul_of_nonneg_left (by simpa [hinge] using hinge_dist r x 3) (m.pos r).le

lemma ridge_anti : Antitone (ridge m) := by
  intro x y h
  apply sub_le_sub_left
  apply (hinge_summable m x).tsum_le_tsum _ (hinge_summable m y)
  intro r
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (max_le_max (sub_le_sub h le_rfl) le_rfl) le_rfl) (m.pos r).le

lemma ridge_bound (x y : ℝ) : ridge m x - ridge m y ≤ |x-y| := by
  unfold ridge
  rw [sub_sub_sub_cancel_left]
  refine le_trans (b := (∑' r, m.w r) * |x-y|) ?_
    (mul_le_of_le_one_left (abs_nonneg _) m.small.le)
  have h := (hinge_summable m y).hasSum.sub (hinge_summable m x).hasSum
  refine hasSum_le (fun r => ?_) h (m.summ.hasSum.mul_right _)
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (m.pos r).le
  exact (abs_sub_le_iff.mp (hinge_dist r x y)).2

lemma ridge_three : ridge m 3 = 2 := by simp [ridge, hinge]

-- Two distinct supporting slopes at every rational, without computing
-- derivatives of the infinite series.
def kLeft (a : ℚ) (r : ℚ) : ℝ := if (r : ℝ) < a then m.w r else 0
def kRight (a : ℚ) (r : ℚ) : ℝ := if (r : ℝ) ≤ a then m.w r else 0

theorem corners (a : ℚ) :
    ∃ k l : ℝ, k < l ∧
      (∀ x, ridge m x + k * x ≤ ridge m a + k * a) ∧
      (∀ x, ridge m x + l * x ≤ ridge m a + l * a) := by
  have hs₁ : Summable (kLeft m a) := by
    refine Summable.of_norm_bounded m.summ (fun r => ?_)
    unfold kLeft
    split <;> simp [(m.pos r).le, Real.norm_eq_abs, abs_of_pos (m.pos r)]
  have hs₂ : Summable (kRight m a) := by
    refine Summable.of_norm_bounded m.summ (fun r => ?_)
    unfold kRight
    split <;> simp [(m.pos r).le, Real.norm_eq_abs, abs_of_pos (m.pos r)]
  have sup (k : ℚ → ℝ) (hs : Summable k)
      (hk : ∀ r, (k r = 0 ∧ (a : ℝ) ≤ r) ∨ (k r = m.w r ∧ (r : ℝ) ≤ a)) (x : ℝ) :
      ridge m x + (∑' r, k r) * x ≤ ridge m a + (∑' r, k r) * a := by
    have h : (∑' r, k r) * (x - a) ≤
        (∑' r, m.w r * hinge r x) - ∑' r, m.w r * hinge r a := by
      refine hasSum_le (fun r => ?_) (hs.hasSum.mul_right _) <|
        (hinge_summable m x).hasSum.sub (hinge_summable m a).hasSum
      rcases hk r with ⟨hr,ha⟩ | ⟨hr,ha⟩
      · rw [hr, zero_mul, ← mul_sub]
        apply mul_nonneg (m.pos r).le
        unfold hinge
        rw [max_eq_right (sub_nonpos.mpr ha)]
        linarith [le_max_right (x-(r:ℝ)) 0]
      · rw [hr, ← mul_sub]
        apply mul_le_mul_of_nonneg_left _ (m.pos r).le
        unfold hinge
        rw [max_eq_left (sub_nonneg.mpr ha)]
        linarith [le_max_left (x-(r:ℝ)) 0]
    unfold ridge
    linarith
  refine ⟨_, _, hs₁.tsum_lt_tsum (i := a) ?_ ?_ hs₂, sup _ hs₁ ?_, sup _ hs₂ ?_⟩
  · intro r
    unfold kLeft kRight
    split_ifs <;> first | exact le_rfl | exact (m.pos r).le | linarith
  · simpa [kLeft,kRight] using m.pos a
  · intro r
    unfold kLeft
    split
    · exact Or.inr ⟨rfl, by linarith⟩
    · exact Or.inl ⟨rfl, by linarith⟩
  · intro r
    unfold kRight
    split
    · exact Or.inr ⟨rfl, by assumption⟩
    · exact Or.inl ⟨rfl, by linarith⟩


/-- No continuously differentiable traversal of the ridge is possible,
even if the path may leave the sorted cone. -/
theorem no_path (u v : ℝ → ℝ) (hu : ContDiffOn ℝ 1 u (Icc 0 1))
    (hv : ContDiffOn ℝ 1 v (Icc 0 1))
    (h0 : u 0 = 3) (h1 : u 1 = 4)
    (he : ∀ t ∈ Icc (0:ℝ) 1, v t = ridge m (u t)) : False := by
  have hi : Ioo (0:ℝ) 1 ⊆ Icc 0 1 := Ioo_subset_Icc_self
  obtain ⟨c,hc,hd⟩ := exists_deriv_eq_slope u zero_lt_one hu.continuousOn
    ((hu.differentiableOn le_rfl).mono hi)
  rw [h0,h1] at hd
  have hp : 0 < deriv u c := by rw [hd]; norm_num
  have hdc := ((hu.mono hi).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt
    (isOpen_Ioo.mem_nhds hc)
  have hh : ∀ᶠ t in 𝓝 c, t ∈ Ioo (0 : ℝ) 1 ∧ 0 < deriv u t :=
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hc)).and
      (hdc.eventually (lt_mem_nhds hp))
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.mp hh
  let b := c + δ/2
  have hcb : c < b := by unfold b; linarith
  have aux (t : ℝ) (ht : t ∈ Icc c b) : t ∈ Ioo (0:ℝ) 1 ∧ 0 < deriv u t := by
    apply hsub
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have ht' : t ≤ c + δ / 2 := ht.2
    linarith
  have co := hu.continuousOn.mono (show Icc c b ⊆ Icc (0:ℝ) 1 from
    fun t ht => hi (aux t ht).1)
  have inc := strictMonoOn_of_deriv_pos (convex_Icc c b) co
    (fun t ht => (aux t (interior_subset ht)).2)
  obtain ⟨a,ha,hb⟩ := exists_rat_btwn
    (inc (left_mem_Icc.mpr hcb.le) (right_mem_Icc.mpr hcb.le) hcb)
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hcb.le co
    (show (a : ℝ) ∈ Icc (u c) (u b) from ⟨ha.le,hb.le⟩)
  have hn : Icc (0:ℝ) 1 ∈ 𝓝 t := mem_of_superset
    (isOpen_Ioo.mem_nhds (aux t ht).1) hi
  have du := ((hu.differentiableOn le_rfl).differentiableAt hn).hasDerivAt
  have dv := ((hv.differentiableOn le_rfl).differentiableAt hn).hasDerivAt
  have hz (k : ℝ) (hk : ∀ x, ridge m x + k * x ≤ ridge m a + k * a) :
      deriv v t + k * deriv u t = 0 := by
    have hmax : IsLocalMax (fun s => v s + k * u s) t := by
      filter_upwards [hn] with s hs
      change v s + k * u s ≤ v t + k * u t
      rw [he s hs, he t (mem_of_mem_nhds hn), ht']
      exact hk _
    exact hmax.hasDerivAt_eq_zero (dv.add (du.const_mul k))
  obtain ⟨k,l,hkl,hk,hl⟩ := corners m a
  linarith only [hz k hk, hz l hl, mul_lt_mul_of_pos_right hkl (aux t ht).2]



-- A smooth increasing detector for a positive quadrant.
open Real
abbrev Plane := ℝ × ℝ
def gate (a b : ℝ) (p : Plane) :=
  smoothTransition (p.1 - a) * smoothTransition (p.2 - b)

lemma gate_smooth (a b : ℝ) : ContDiff ℝ 1 (gate a b) := by
  have h : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff (n := 1)
  exact (h.comp (contDiff_fst.sub contDiff_const)).mul
    (h.comp (contDiff_snd.sub contDiff_const))

lemma transition_lip : ∃ K : ℝ≥0, LipschitzWith K smoothTransition := by
  have h : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff (n := 1)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (h.continuous_deriv le_rfl).continuousOn
  refine ⟨C.toNNReal, lipschitzWith_of_nnnorm_deriv_le (h.differentiable le_rfl) ?_⟩
  intro x
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  by_cases h₀ : x < 0
  · have he : smoothTransition =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [gt_mem_nhds h₀] with y hy
      exact smoothTransition.zero_of_nonpos hy.le
    rw [he.deriv_eq, deriv_const, norm_zero]
    exact NNReal.coe_nonneg _
  by_cases h₁ : 1 < x
  · have he : smoothTransition =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [lt_mem_nhds h₁] with y hy
      exact smoothTransition.one_of_one_le hy.le
    rw [he.deriv_eq, deriv_const, norm_zero]
    exact NNReal.coe_nonneg _
  exact (hC x ⟨le_of_not_gt h₀,le_of_not_gt h₁⟩).trans (Real.le_coe_toNNReal _)

lemma gate_lip {K : ℝ≥0} (h : LipschitzWith K smoothTransition)
    (a b : ℝ) : LipschitzWith (K+K) (gate a b) := by
  have hx (t s c : ℝ) : |smoothTransition (t-c) - smoothTransition (s-c)| ≤
      (K:ℝ) * dist t s := by
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using h.dist_le_mul (t-c) (s-c)
  rw [lipschitzWith_iff_dist_le_mul]
  intro p z
  rw [Real.dist_eq, Prod.dist_eq, NNReal.coe_add, add_mul]
  let T := smoothTransition
  have hs (r s : ℝ) : |T r * s| ≤ |s| := by
    rw [abs_mul,abs_of_nonneg (smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)
  unfold gate
  rw [show T (p.1-a) * T (p.2-b) - T (z.1-a) * T (z.2-b) =
    T (p.1-a) * (T (p.2-b) - T (z.2-b)) + T (z.2-b) * (T (p.1-a) - T (z.1-a)) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((hs _ _).trans ((hx _ _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) K.2)))
    ((hs _ _).trans ((hx _ _ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) K.2))))

def wall (a b : ℚ → ℝ) (p : Plane) := ∑' r, m.w r * gate (a r) (b r) p

lemma wall_sum (a b : ℚ → ℝ) (p : Plane) :
    Summable (fun r => m.w r * gate (a r) (b r) p) := by
  apply Summable.of_norm_bounded m.summ
  intro r
  unfold gate
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (m.pos r).le (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)))]
  exact mul_le_of_le_one_right (m.pos r).le
    (mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _))

lemma wall_smooth (a b : ℚ → ℝ) : ContDiff ℝ 1 (wall m a b) := by
  obtain ⟨K,hK⟩ := transition_lip
  let f (r : ℚ) (x : Plane) := m.w r * gate (a r) (b r) x
  have hd (r : ℚ) : ContDiff ℝ 1 (f r) :=
    contDiff_const.mul (gate_smooth _ _)
  have bound (r : ℚ) (x : Plane) :
      ‖fderiv ℝ (f r) x‖ ≤ m.w r * ((K+K : ℝ≥0) : ℝ) := by
    unfold f
    rw [fderiv_const_mul ((gate_smooth _ _).differentiable le_rfl _),
      norm_smul, Real.norm_eq_abs, abs_of_pos (m.pos _)]
    exact mul_le_mul_of_nonneg_left
      (norm_fderiv_le_of_lipschitz ℝ (gate_lip hK _ _)) (m.pos _).le
  have hs := m.summ.mul_right ((K+K : ℝ≥0) : ℝ)
  apply contDiff_one_iff_hasFDerivAt.mpr
  exact ⟨_, continuous_tsum (fun i => (hd i).continuous_fderiv le_rfl) hs bound,
    hasFDerivAt_tsum hs (fun i x => ((hd i).differentiable le_rfl x).hasFDerivAt)
      bound (wall_sum m a b 0)⟩


lemma wall_mono (a b : ℚ → ℝ) : Monotone (wall m a b) := by
  intro x y h
  apply (wall_sum m a b x).tsum_le_tsum _ (wall_sum m a b y)
  intro r
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (smoothTransition.monotone (sub_le_sub h.1 le_rfl))
    (smoothTransition.monotone (sub_le_sub h.2 le_rfl))
    (smoothTransition.nonneg _) (smoothTransition.nonneg _)) (m.pos r).le

lemma wall_zero {a b : ℚ → ℝ} {p : Plane}
    (hp : ∀ r, a r < p.1 → p.2 ≤ b r) : wall m a b p = 0 := by
  unfold wall
  calc
    _ = ∑' _r : ℚ, (0:ℝ) := by
      apply tsum_congr
      intro r
      unfold gate
      by_cases hr : a r < p.1
      · rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr (hp r hr)), mul_zero, mul_zero]
      · rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt hr)), zero_mul, mul_zero]
    _ = 0 := by simp

lemma wall_pos {a b : ℚ → ℝ} {p : Plane} (r : ℚ)
    (ha : a r < p.1) (hb : b r < p.2) : 0 < wall m a b p :=
  (wall_sum m a b p).tsum_pos (fun i => mul_nonneg (m.pos i).le
      (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))) r
    (mul_pos (m.pos r) (mul_pos (smoothTransition.pos_of_pos (sub_pos.mpr ha))
       (smoothTransition.pos_of_pos (sub_pos.mpr hb))))

def phi (p : Plane) :=
  wall m (fun r => r) (fun r => ridge m r) p -
    wall m (fun r => - (r : ℝ)) (fun r => -ridge m r) (-p)

lemma phi_smooth : ContDiff ℝ 1 (phi m) :=
  (wall_smooth m _ _).sub ((wall_smooth m _ _).comp contDiff_id.neg)

lemma phi_mono : Monotone (phi m) := by
  intro p q h
  exact sub_le_sub (wall_mono m _ _ h) (wall_mono m _ _ (show -q ≤ -p from ⟨neg_le_neg h.1,neg_le_neg h.2⟩))

theorem phi_zero (x y : ℝ) : phi m (x,y) = 0 ↔ y = ridge m x := by
  have hu (hy : y ≤ ridge m x) :
      wall m (fun r => r) (fun r => ridge m r) (x,y) = 0 :=
    wall_zero m (fun _ h => hy.trans (ridge_anti m h.le))
  have hl (hy : ridge m x ≤ y) :
      wall m (fun r => - (r : ℝ)) (fun r => -ridge m r) (-(x,y)) = 0 := by
    apply wall_zero
    intro r h
    change -(r:ℝ) < -x at h
    exact neg_le_neg ((ridge_anti m (neg_lt_neg_iff.mp h).le).trans hy)
  unfold phi
  constructor
  · intro he
    rcases lt_trichotomy y (ridge m x) with h | h | h
    · obtain ⟨r,hr,hs⟩ := exists_rat_btwn (show x < x + (ridge m x - y) by linarith)
      have ht := ridge_bound m x r
      rw [abs_of_neg (sub_neg.mpr hr)] at ht
      have hh := wall_pos m (a := fun t => -(t:ℝ)) (b := fun t => -ridge m t)
        (p := -(x,y)) r (neg_lt_neg hr) (neg_lt_neg (by change y < ridge m r; linarith))
      rw [hu h.le, zero_sub, neg_eq_zero] at he
      exact False.elim (hh.ne' he)
    · exact h
    · obtain ⟨r,hr,hs⟩ := exists_rat_btwn (show x - (y - ridge m x) < x by linarith)
      have ht := ridge_bound m r x
      rw [abs_of_neg (sub_neg.mpr hs)] at ht
      have hh := wall_pos m (a := fun t => t) (b := fun t => ridge m t)
        (p := (x,y)) r hs (by change ridge m r < y; linarith)
      rw [hl h.le, sub_zero] at he
      exact False.elim (hh.ne' he)
  · intro he
    rw [hu he.le, hl he.ge, sub_zero]

/-- The ordered nonnegative cone in dimension two. -/
def D : Set Plane := {p | p.2 ≤ p.1 ∧ 0 ≤ p.2}

/-- Conjecture 16 restricted to dimension two and a singleton family.
All 1-by-1 minors are included. Larger minors do not exist.
The hypotheses here even require a global extension of the C¹ function
and nonnegative partial derivatives throughout the entire plane. -/
def SingletonPathClaim : Prop :=
  ∀ F : Plane → ℝ, ContDiff ℝ 1 F →
    (∀ x y : ℝ, 0 ≤ deriv (fun s => F (s,y)) x ∧ 0 ≤ deriv (fun t => F (x,t)) y) →
    ∀ p q : Plane, p ∈ D → q ∈ D → F p ≤ F q →
    ∃ γ : ℝ → Plane, ContDiffOn ℝ 1 γ (Icc 0 1) ∧
      MapsTo γ (Icc 0 1) D ∧ γ 0 = p ∧ γ 1 = q ∧
      MonotoneOn (F ∘ γ) (Icc 0 1)

/-- A full negative answer to the general C¹ path conjecture.
It makes no assertion about the special L-order kernel of Example 1a. -/
theorem counterexample : ¬ SingletonPathClaim := by
  intro h
  obtain ⟨m⟩ := mass_exists
  have hd (x y : ℝ) : 0 ≤ deriv (fun s => phi m (s,y)) x ∧
      0 ≤ deriv (fun t => phi m (x,t)) y := by
    have h₁ : Monotone (fun s => phi m (s,y)) :=
      fun _ _ h => phi_mono m (show (_, y) ≤ (_, y) from ⟨h, le_rfl⟩)
    have h₂ : Monotone (fun t => phi m (x,t)) :=
      fun _ _ h => phi_mono m (show (x, _) ≤ (x, _) from ⟨le_rfl,h⟩)
    exact ⟨h₁.deriv_nonneg,h₂.deriv_nonneg⟩
  have h₃ : (3, ridge m 3) ∈ D := by
    rw [ridge_three]
    norm_num [D]
  have h₄ : (4, ridge m 4) ∈ D := by
    have ha := ridge_bound m 3 4
    have hb := ridge_bound m 4 3
    rw [ridge_three] at ha hb
    norm_num at ha hb
    exact ⟨by change ridge m 4 ≤ 4; linarith, by change 0 ≤ ridge m 4; linarith⟩
  have ez (x : ℝ) := (phi_zero m x (ridge m x)).mpr rfl
  obtain ⟨γ,hs,_,h0,h1,hm⟩ := h (phi m) (phi_smooth m) hd _ _ h₃ h₄
    (by rw [ez,ez])
  refine no_path m _ _ hs.fst hs.snd (by simp [h0]) (by simp [h1]) ?_
  intro t ht
  apply (phi_zero m _ _).mp
  have ha := hm (left_mem_Icc.mpr zero_le_one) ht ht.1
  have hb := hm ht (right_mem_Icc.mpr zero_le_one) ht.2
  simp only [Function.comp_apply,h0,h1,ez] at ha hb
  exact le_antisymm hb ha

end Klemes
#print axioms Klemes.counterexample
end

/- ======== 02   KLPathPair ======== -/

/-!
# A pair of functions for Klemeš's path conjecture

The two gradients have all their ordered minors strictly positive
at every point off the common zero set. At the zero set both gradients
are zero. The endpoints lie strictly inside the ordered positive cone,
and even allowing a path in the entire plane cannot help.
-/

noncomputable section
namespace Klemes
open Set Real Filter Topology

namespace Pair
set_option maxHeartbeats 600000

def dx (F : Plane → ℝ) (x y : ℝ) := deriv (fun s => F (s,y)) x
def dy (F : Plane → ℝ) (x y : ℝ) := deriv (fun t => F (x,t)) y

def jac (F G : Plane → ℝ) (x y : ℝ) := dx F x y * dy G x y - dy F x y * dx G x y

def Strict (F G : Plane → ℝ) (x y : ℝ) : Prop :=
  0 < dx F x y ∧ 0 < dy F x y ∧ 0 < dx G x y ∧ 0 < dy G x y ∧ 0 < jac F G x y

def TN (F G : Plane → ℝ) (x y : ℝ) : Prop :=
  0 ≤ dx F x y ∧ 0 ≤ dy F x y ∧ 0 ≤ dx G x y ∧ 0 ≤ dy G x y ∧ 0 ≤ jac F G x y

def Flat (F G : Plane → ℝ) (x y : ℝ) : Prop :=
  dx F x y = 0 ∧ dy F x y = 0 ∧ dx G x y = 0 ∧ dy G x y = 0

def H (z p : ℝ) := exp z * smoothTransition p - exp (-z) * smoothTransition (-p)

private def A (z p : ℝ) :=
  exp z * deriv smoothTransition p + exp (-z) * deriv smoothTransition (-p)

private def B (z p : ℝ) :=
  exp z * smoothTransition p + exp (-z) * smoothTransition (-p)

private lemma smooth_d : Differentiable ℝ smoothTransition :=
  (smoothTransition.contDiff (n := 1)).differentiable le_rfl

private lemma dH {z p : ℝ → ℝ} {t u v : ℝ} (hz : HasDerivAt z u t)
    (hp : HasDerivAt p v t) :
    HasDerivAt (fun r => H (z r) (p r)) (A (z t) (p t)*v + B (z t) (p t)*u) t := by
  have hf := hz.exp.mul ((smooth_d _).hasDerivAt.comp t hp)
  have hg := hz.neg.exp.mul ((smooth_d _).hasDerivAt.comp t hp.neg)
  apply (hf.fun_sub hg).congr_deriv
  simp only [A,B,Function.comp_apply,Pi.neg_apply]
  ring

private lemma A_nonneg (z p : ℝ) : 0 ≤ A z p :=
  add_nonneg (mul_nonneg (exp_pos _).le smoothTransition.monotone.deriv_nonneg)
    (mul_nonneg (exp_pos _).le smoothTransition.monotone.deriv_nonneg)

private lemma A_zero (z : ℝ) : A z 0 = 0 := by
  have h : IsLocalMin smoothTransition 0 := by
    filter_upwards with p
    rw [smoothTransition.zero]
    exact smoothTransition.nonneg _
  simp [A,h.deriv_eq_zero]

private lemma B_zero (z : ℝ) : B z 0 = 0 := by simp [B]

private lemma B_pos (z : ℝ) {p : ℝ} (h : p ≠ 0) : 0 < B z p := by
  rcases lt_or_gt_of_ne h with h|h
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (exp_pos _).le (smoothTransition.nonneg _))
      (mul_pos (exp_pos _) (smoothTransition.pos_of_pos (neg_pos.mpr h)))
  exact add_pos_of_pos_of_nonneg (mul_pos (exp_pos _) (smoothTransition.pos_of_pos h))
    (mul_nonneg (exp_pos _).le (smoothTransition.nonneg _))

private lemma H_pos (z : ℝ) {p : ℝ} (h : 0 < p) : 0 < H z p := by
  rw [H,smoothTransition.zero_of_nonpos (neg_nonpos.mpr h.le),mul_zero,sub_zero]
  exact mul_pos (exp_pos _) (smoothTransition.pos_of_pos h)

private lemma H_neg (z : ℝ) {p : ℝ} (h : p < 0) : H z p < 0 := by
  rw [H,smoothTransition.zero_of_nonpos h.le,mul_zero,zero_sub]
  exact neg_neg_of_pos (mul_pos (exp_pos _) (smoothTransition.pos_of_pos (neg_pos.mpr h)))

variable (m : Mass)

/-- Any positive weight gives the same zero level set. -/
def member (α : ℝ) (p : Plane) :=
  H p.1 (phi m p) + α * H p.2 (phi m p)

lemma smooth (α : ℝ) : ContDiff ℝ 1 (member m α) := by
  have g : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff (n := 1)
  have h (z : Plane → ℝ) (hz : ContDiff ℝ 1 z) :
      ContDiff ℝ 1 (fun p => H (z p) (phi m p)) :=
    (hz.exp.mul (g.comp (phi_smooth m))).sub (hz.neg.exp.mul (g.comp (phi_smooth m).neg))
  exact (h _ contDiff_fst).add (contDiff_const.mul (h _ contDiff_snd))

lemma level {α : ℝ} (hα : 0 < α) (x y : ℝ) :
    member m α (x,y) = 0 ↔ y = ridge m x := by
  rw [← phi_zero]
  constructor
  · intro he
    rcases lt_trichotomy (phi m (x,y)) 0 with h|h|h
    · exact False.elim ((add_neg (H_neg x h) (mul_neg_of_pos_of_neg hα (H_neg y h))).ne he)
    · exact h
    exact False.elim ((add_pos (H_pos x h) (mul_pos hα (H_pos y h))).ne' he)
  · intro he
    simp [member,H,he]

private lemma deriv_dx (x y α : ℝ) :
    dx (member m α) x y = (A x (phi m (x,y)) + α * A y (phi m (x,y))) *
      dx (phi m) x y + B x (phi m (x,y)) := by
  have hc : ContDiff ℝ 1 (fun s => phi m (s,y)) :=
    (phi_smooth m).comp (contDiff_id.prodMk contDiff_const)
  have hp : HasDerivAt (fun s => phi m (s,y)) (dx (phi m) x y) x :=
    (hc.differentiable le_rfl x).hasDerivAt
  have h := (dH (hasDerivAt_id' x) hp).fun_add ((dH (hasDerivAt_const x y) hp).const_mul α)
  apply HasDerivAt.deriv
  apply h.congr_deriv
  ring

private lemma deriv_dy (x y α : ℝ) :
    dy (member m α) x y = (A x (phi m (x,y)) + α * A y (phi m (x,y))) *
      dy (phi m) x y + α * B y (phi m (x,y)) := by
  have hc : ContDiff ℝ 1 (fun t => phi m (x,t)) :=
    (phi_smooth m).comp (contDiff_const.prodMk contDiff_id)
  have hp : HasDerivAt (fun t => phi m (x,t)) (dy (phi m) x y) y :=
    (hc.differentiable le_rfl y).hasDerivAt
  have h := (dH (hasDerivAt_const y x) hp).fun_add ((dH (hasDerivAt_id' y) hp).const_mul α)
  apply HasDerivAt.deriv
  apply h.congr_deriv
  ring

private lemma slopes (x y : ℝ) : 0 ≤ dx (phi m) x y ∧ 0 ≤ dy (phi m) x y := by
  have hs : Monotone (fun s => phi m (s,y)) :=
    fun _ _ h => phi_mono m (show (_,y) ≤ (_,y) from ⟨h,le_rfl⟩)
  have ht : Monotone (fun t => phi m (x,t)) :=
    fun _ _ h => phi_mono m (show (x,_) ≤ (x,_) from ⟨le_rfl,h⟩)
  exact ⟨hs.deriv_nonneg,ht.deriv_nonneg⟩

lemma flat {x y : ℝ} (h : y = ridge m x) (α β : ℝ) :
    Flat (member m α) (member m β) x y := by
  simp [Flat,deriv_dx,deriv_dy,(phi_zero m x y).mpr h,A_zero,B_zero]

lemma strict {x y α β : ℝ} (hα : 0 < α) (hβ : α < β) (h : y ≠ ridge m x) :
    Strict (member m α) (member m β) x y := by
  have hp := mt (phi_zero m x y).mp h
  obtain ⟨hs,ht⟩ := slopes m x y
  have ha := A_nonneg x (phi m (x,y))
  have hb := A_nonneg y (phi m (x,y))
  have hx := B_pos x hp
  have hy := B_pos y hp
  have hb0 := hα.trans hβ
  simp only [Strict,jac,deriv_dx,deriv_dy]
  refine ⟨by positivity,by positivity,by positivity,by positivity,?_⟩
  have hpos := mul_pos (sub_pos.mpr hβ) (add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg (mul_nonneg ha hy.le) hs) (mul_nonneg (mul_nonneg hx.le hb) ht))
    (mul_pos hx hy))
  linarith only [hpos]

lemma nonnegative {α β : ℝ} (hα : 0 < α) (hβ : α < β) (x y : ℝ) :
    TN (member m α) (member m β) x y := by
  by_cases h : y = ridge m x
  · obtain ⟨a,b,c,d⟩ := flat m h α β
    simp only [TN,jac,a,b,c,d,mul_zero,sub_zero,le_refl,and_self]
  obtain ⟨a,b,c,d,e⟩ := strict m hα hβ h
  exact ⟨a.le,b.le,c.le,d.le,e.le⟩

lemma impossible {α : ℝ} (hα : 0 < α)
    {γ : ℝ → Plane} (hs : ContDiffOn ℝ 1 γ (Icc 0 1))
    (h0 : γ 0 = (3,ridge m 3)) (h1 : γ 1 = (4,ridge m 4))
    (hm : MonotoneOn (member m α ∘ γ) (Icc 0 1)) : False := by
  have ez (x : ℝ) := (level m hα x (ridge m x)).mpr rfl
  refine no_path m _ _ hs.fst hs.snd (by simp [h0]) (by simp [h1]) ?_
  intro t ht
  apply (level m hα _ _).mp
  have ha := hm (left_mem_Icc.mpr zero_le_one) ht ht.1
  have hb := hm ht (right_mem_Icc.mpr zero_le_one) ht.2
  simp only [Function.comp_apply,h0,h1,ez] at ha hb
  exact le_antisymm hb ha

/-- The same two endpoints work for every strictly increasing pair of
positive parameters, without requiring the path to stay in the cone. -/
theorem family {α β : ℝ} (hα : 0 < α) (hβ : α < β) :
    ContDiff ℝ 1 (member m α) ∧ ContDiff ℝ 1 (member m β) ∧
    (∀ x y, TN (member m α) (member m β) x y) ∧
    (∀ x y, member m α (x,y) ≠ 0 → Strict (member m α) (member m β) x y) ∧
    (∀ x y, member m α (x,y) = 0 → Flat (member m α) (member m β) x y) ∧
    Strict (member m α) (member m β) 3 1 ∧
    (∀ x, member m α (x,ridge m x) = 0 ∧ member m β (x,ridge m x) = 0) ∧
    0 < ridge m 3 ∧ ridge m 3 < 3 ∧ 0 < ridge m 4 ∧ ridge m 4 < 4 ∧
    ¬ ∃ γ : ℝ → Plane, ContDiffOn ℝ 1 γ (Icc 0 1) ∧
      γ 0 = (3,ridge m 3) ∧ γ 1 = (4,ridge m 4) ∧
      MonotoneOn (member m α ∘ γ) (Icc 0 1) := by
  have ha := ridge_bound m 3 4
  have hb := ridge_bound m 4 3
  rw [ridge_three] at ha hb
  norm_num at ha hb
  refine ⟨smooth m α, smooth m β, nonnegative m hα hβ,
    fun x y he => strict m hα hβ (mt (level m hα x y).mpr he),
    fun x y he => flat m ((level m hα x y).mp he) α β,
    strict m hα hβ (by norm_num [ridge_three]),
    fun x => ⟨(level m hα _ _).mpr rfl, (level m (hα.trans hβ) _ _).mpr rfl⟩,
    by norm_num [ridge_three], by norm_num [ridge_three], by linarith,
    by linarith, ?_⟩
  rintro ⟨γ,hs,h0,h1,hm⟩
  exact impossible m hα hs h0 h1 hm

end Pair

/-- A restriction of Conjecture 16 to two ordered functions in dimension
two. We require globally nonnegative minors, and all minors must even be
strictly positive at some point strictly inside the cone. The endpoints
are distinct, also strictly inside, and at the same zero level. -/
def PairPathClaim : Prop :=
  ∀ F G : Plane → ℝ, ContDiff ℝ 1 F → ContDiff ℝ 1 G →
    (∀ x y, Pair.TN F G x y) →
    (∃ x y, 0 < y ∧ y < x ∧ Pair.Strict F G x y) →
    ∀ p q : Plane, p ≠ q → 0 < p.2 → p.2 < p.1 → 0 < q.2 → q.2 < q.1 →
    F p = 0 → F q = 0 → G p = 0 → G q = 0 →
    ∃ γ : ℝ → Plane, ContDiffOn ℝ 1 γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) D ∧
      γ 0 = p ∧ γ 1 = q ∧ MonotoneOn (F ∘ γ) (Icc 0 1) ∧
      MonotoneOn (G ∘ γ) (Icc 0 1)

theorem pair_counterexample : ¬ PairPathClaim := by
  intro h
  obtain ⟨m⟩ := mass_exists
  obtain ⟨hf,hg,htn,_,_,hpos,hzero,h3,h3',h4,h4',hno⟩ :=
    Pair.family m zero_lt_one (show (1:ℝ) < 2 by norm_num)
  obtain ⟨γ,hs,_,h0,h1,hm,_⟩ := h _ _ hf hg htn
    ⟨3,1,one_pos,by norm_num,hpos⟩ (3,ridge m 3) (4,ridge m 4)
    (by intro he; norm_num at he) h3 h3' h4 h4'
    (hzero 3).1 (hzero 4).1 (hzero 3).2 (hzero 4).2
  exact hno ⟨γ,hs,h0,h1,hm⟩

end Klemes
#print axioms Klemes.Pair.family
#print axioms Klemes.pair_counterexample
end

/- ======== 03   KLPathPairSmooth ======== -/

/-!
# A globally smooth counterexample to the path conjecture

The transition function is constant on both tails. After a translation,
its germ at any point therefore agrees with its germ at a point of a
fixed compact interval. The same observation in two coordinates bounds
each iterated derivative of every translated gate uniformly. Summability
of the masses now gives smoothness of both walls and all family members.
-/

noncomputable section
namespace Klemes
open Real Set Filter Topology
open scoped ContDiff

lemma gate_infty (a b : ℝ) : ContDiff ℝ ∞ (gate a b) := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  exact (h.comp (contDiff_fst.sub contDiff_const)).mul
    (h.comp (contDiff_snd.sub contDiff_const))

/-- A translated copy near the origin can always be taken from the
compact interval, including when the transition is locally constant. -/
private lemma transition_germ (x : ℝ) :
    ∃ u ∈ Icc (-1:ℝ) 2,
      ∀ᶠ z : ℝ in 𝓝 0, smoothTransition (z+x) = smoothTransition (z+u) := by
  by_cases hx : x < 0
  · refine ⟨-1, by norm_num, ?_⟩
    filter_upwards [gt_mem_nhds (neg_pos.mpr hx), gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)]
      with z hz hz'
    rw [smoothTransition.zero_of_nonpos (show z+x ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (show z+(-1) ≤ 0 by linarith)]
  by_cases hx' : 1 < x
  · refine ⟨2, by norm_num, ?_⟩
    filter_upwards [lt_mem_nhds (sub_neg.mpr hx'), lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)]
      with z hz hz'
    rw [smoothTransition.one_of_one_le (show 1 ≤ z+x by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ z+2 by linarith)]
  exact ⟨x, ⟨by linarith, by linarith⟩, Eventually.of_forall (fun _ => rfl)⟩

/-- The same compact square controls all shifts and derivative orders. -/
private lemma gate_germ (a b : ℝ) (p : Plane) :
    ∃ q ∈ (Icc (-1:ℝ) 2) ×ˢ (Icc (-1:ℝ) 2),
      (fun z => gate a b (z+p)) =ᶠ[𝓝 (0:Plane)] (fun z => gate 0 0 (z+q)) := by
  obtain ⟨u,hu,hu'⟩ := transition_germ (p.1-a)
  obtain ⟨v,hv,hv'⟩ := transition_germ (p.2-b)
  refine ⟨(u,v), ⟨hu,hv⟩, ?_⟩
  have hfst : Tendsto (fun z : Plane => z.1) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  have hsnd : Tendsto (fun z : Plane => z.2) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  filter_upwards [hfst.eventually hu', hsnd.eventually hv'] with z hz hz'
  change smoothTransition (z.1+p.1-a) * smoothTransition (z.2+p.2-b) =
    smoothTransition (z.1+u-0) * smoothTransition (z.2+v-0)
  rw [add_sub_assoc, add_sub_assoc z.2, sub_zero, sub_zero, hz, hz']

theorem gate_derivative_bound (k : ℕ) :
    ∃ C : ℝ, ∀ a b : ℝ, ∀ p : Plane, ‖iteratedFDeriv ℝ k (gate a b) p‖ ≤ C := by
  have hs : IsCompact ((Icc (-1:ℝ) 2) ×ˢ (Icc (-1:ℝ) 2)) :=
    isCompact_Icc.prod isCompact_Icc
  have hc := (contDiff_infty.mp (gate_infty 0 0) k).continuous_iteratedFDeriv'
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun a b p => ?_⟩
  obtain ⟨q,hq,h⟩ := gate_germ a b p
  have he := (h.iteratedFDeriv ℝ k).eq_of_nhds
  rw [iteratedFDeriv_comp_add_right, iteratedFDeriv_comp_add_right, zero_add, zero_add] at he
  rw [he]
  exact hC q hq

variable (m : Mass)

theorem wall_infty (a b : ℚ → ℝ) : ContDiff ℝ ∞ (wall m a b) := by
  choose C hC using gate_derivative_bound
  let f (r : ℚ) := m.w r • gate (a r) (b r)
  have hf (r : ℚ) : ContDiff ℝ ∞ (f r) := (gate_infty _ _).const_smul (m.w r)
  refine contDiff_tsum (v := fun k r => m.w r * C k) hf
    (fun k _ => m.summ.mul_right (C k)) ?_
  intro k r p _
  have hk : ContDiffAt ℝ k (gate (a r) (b r)) p :=
    (contDiff_infty.mp (gate_infty _ _) k).contDiffAt
  change ‖iteratedFDeriv ℝ k (m.w r • gate (a r) (b r)) p‖ ≤ m.w r * C k
  rw [iteratedFDeriv_const_smul_apply hk, norm_smul, Real.norm_eq_abs, abs_of_pos (m.pos r)]
  exact mul_le_mul_of_nonneg_left (hC k _ _ _) (m.pos r).le

theorem phi_infty : ContDiff ℝ ∞ (phi m) :=
  (wall_infty m _ _).sub ((wall_infty m _ _).comp contDiff_id.neg)

namespace Pair

theorem member_infty (α : ℝ) : ContDiff ℝ ∞ (member m α) := by
  have g : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have h (z : Plane → ℝ) (hz : ContDiff ℝ ∞ z) :
      ContDiff ℝ ∞ (fun p => H (z p) (phi m p)) :=
    (hz.exp.mul (g.comp (phi_infty m))).sub (hz.neg.exp.mul (g.comp (phi_infty m).neg))
  exact (h _ contDiff_fst).add (contDiff_const.mul (h _ contDiff_snd))

/-- The whole family is smooth on the plane. All five minors are
positive away from the common zero set and vanish on that set. -/
theorem smooth_family {α β : ℝ} (hα : 0 < α) (hβ : α < β) :
    ContDiff ℝ ∞ (member m α) ∧ ContDiff ℝ ∞ (member m β) ∧
    (∀ x y, TN (member m α) (member m β) x y) ∧
    (∀ x y, member m α (x,y) ≠ 0 → Strict (member m α) (member m β) x y) ∧
    (∀ x y, member m α (x,y) = 0 → Flat (member m α) (member m β) x y) ∧
    Strict (member m α) (member m β) 3 1 ∧
    (∀ x, member m α (x,ridge m x) = 0 ∧ member m β (x,ridge m x) = 0) ∧
    0 < ridge m 3 ∧ ridge m 3 < 3 ∧ 0 < ridge m 4 ∧ ridge m 4 < 4 ∧
    ¬ ∃ γ : ℝ → Plane, ContDiffOn ℝ 1 γ (Icc 0 1) ∧
      γ 0 = (3,ridge m 3) ∧ γ 1 = (4,ridge m 4) ∧
      MonotoneOn (member m α ∘ γ) (Icc 0 1) :=
  ⟨member_infty m α, member_infty m β, (family m hα hβ).2.2⟩

end Pair

/-- Two globally smooth functions with a totally nonnegative Jacobian.
The endpoints are strictly inside the ordered cone. Even a path allowed
to leave the cone cannot make either one of the functions monotone. -/
theorem smooth_pair_counterexample :
    ∃ (F G : Plane → ℝ) (p q : Plane),
      ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
      (∀ x y, Pair.TN F G x y) ∧
      (∀ x y, F (x,y) = 0 ↔ G (x,y) = 0) ∧
      (∀ x y, F (x,y) ≠ 0 → Pair.Strict F G x y) ∧
      (∀ x y, F (x,y) = 0 → Pair.Flat F G x y) ∧
      Pair.Strict F G 3 1 ∧
      p ≠ q ∧ 0 < p.2 ∧ p.2 < p.1 ∧ 0 < q.2 ∧ q.2 < q.1 ∧
      F p = 0 ∧ F q = 0 ∧ G p = 0 ∧ G q = 0 ∧
      ¬ ∃ γ : ℝ → Plane, ContDiffOn ℝ 1 γ (Icc 0 1) ∧
        γ 0 = p ∧ γ 1 = q ∧
        (MonotoneOn (F ∘ γ) (Icc 0 1) ∨ MonotoneOn (G ∘ γ) (Icc 0 1)) := by
  obtain ⟨m⟩ := mass_exists
  have h₁ : (0:ℝ) < 1 := zero_lt_one
  have h₂ : (1:ℝ) < 2 := by norm_num
  obtain ⟨hf,hg,htn,hstrict,hflat,hpos,hzero,h3,h3',h4,h4',hno⟩ :=
    Pair.smooth_family m h₁ h₂
  refine ⟨Pair.member m 1, Pair.member m 2, (3,ridge m 3), (4,ridge m 4),
    hf, hg, htn, fun x y => (Pair.level m h₁ x y).trans (Pair.level m (h₁.trans h₂) x y).symm,
    hstrict, hflat, hpos, by intro h; norm_num at h, h3, h3', h4, h4',
    (hzero 3).1, (hzero 4).1, (hzero 3).2, (hzero 4).2, ?_⟩
  rintro ⟨γ,hs,h0,h1,hm|hm⟩
  · exact hno ⟨γ,hs,h0,h1,hm⟩
  · exact Pair.impossible m (h₁.trans h₂) hs h0 h1 hm

end Klemes

#print axioms Klemes.Pair.smooth_family
#print axioms Klemes.smooth_pair_counterexample
end

/- ======== 04   GradientNegative ======== -/

/-!
# Klemeš, arXiv:0806.2686, Example 3 on p. 37

A negative answer to the question about truncated exponential polynomials.
We use the full three-variable definition and take actual real derivatives.
There is no numerical approximation.
-/

noncomputable section
namespace KlemesGradient

open Finset

set_option maxHeartbeats 3000000

/-- The degree k coefficient of the product of three polynomials, each
truncated at degree r. -/
def coeff (k r : ℕ) (a b c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (r+1), ∑ j ∈ range (r+1), ∑ l ∈ range (r+1),
    if i+j+l = k then a i * b j * c l else 0

def term (x : ℝ) (i : ℕ) : ℝ := x^i / i.factorial
def dterm (x : ℝ) (i : ℕ) : ℝ := (i : ℝ) * x^(i-1) / i.factorial

/-- F_{k,r}(x,y,z) from Klemeš. -/
def F (k r : ℕ) (x y z : ℝ) := coeff k r (term x) (term y) (term z)

def grad (k r : ℕ) (x y z : ℝ) : Fin 3 → ℝ :=
  ![deriv (fun t => F k r t y z) x,
    deriv (fun t => F k r x t z) y,
    deriv (fun t => F k r x y t) z]

def M (r : ℕ) (ks : Fin 3 → ℕ) (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i => grad (ks i) r x y z)

/-- Nonnegative minors in the convention of Conjecture 16. -/
def TN (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ I J : Fin m → Fin 3, Monotone I → Monotone J →
    0 ≤ (A.submatrix I J).det

/-- The n = 3 instance of the question in Example 3. -/
def Claim3 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ x y z : ℝ, x ≥ y → y ≥ z → z ≥ 0 →
    ∀ ks : Fin 3 → ℕ, Monotone ks → (∀ i, r ≤ ks i ∧ ks i ≤ 3*r) →
      TN (M r ks x y z)

lemma dterm_spec (x : ℝ) (i : ℕ) :
    HasDerivAt (fun t => term t i) (dterm x i) x :=
  (hasDerivAt_pow i x).div_const _

lemma dx (k r : ℕ) (x y z : ℝ) :
    deriv (fun t => F k r t y z) x = coeff k r (dterm x) (term y) (term z) := by
  apply HasDerivAt.deriv
  unfold F coeff
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  apply HasDerivAt.fun_sum
  intro l _
  by_cases h : i+j+l = k
  · simp only [if_pos h]
    exact ((dterm_spec x i).mul_const _).mul_const _
  · simp only [if_neg h]
    exact hasDerivAt_const _ _

lemma dy (k r : ℕ) (x y z : ℝ) :
    deriv (fun t => F k r x t z) y = coeff k r (term x) (dterm y) (term z) := by
  apply HasDerivAt.deriv
  unfold F coeff
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  apply HasDerivAt.fun_sum
  intro l _
  by_cases h : i+j+l = k
  · simp only [if_pos h]
    exact ((dterm_spec y j).const_mul _).mul_const _
  · simp only [if_neg h]
    exact hasDerivAt_const _ _

lemma dz (k r : ℕ) (x y z : ℝ) :
    deriv (fun t => F k r x y t) z = coeff k r (term x) (term y) (dterm z) := by
  apply HasDerivAt.deriv
  unfold F coeff
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  apply HasDerivAt.fun_sum
  intro l _
  by_cases h : i+j+l = k
  · simp only [if_pos h]
    exact (dterm_spec z l).const_mul _
  · simp only [if_neg h]
    exact hasDerivAt_const _ _

def rows : Fin 3 → ℕ := ![7, 8, 9]

theorem rows_valid : Monotone rows ∧ (∀ i, 3 ≤ rows i ∧ rows i ≤ 3*3) := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (by decide) | exact (by contradiction)
  · intro i
    fin_cases i <;> decide

theorem coeff7 (a b c : ℕ → ℝ) :
    coeff 7 3 a b c =
      a 1*b 3*c 3 + a 2*b 2*c 3 + a 2*b 3*c 2 + a 3*b 1*c 3 +
        a 3*b 2*c 2 + a 3*b 3*c 1 := by
  simp only [coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false, add_zero, zero_add]
  ring

theorem coeff8 (a b c : ℕ → ℝ) :
    coeff 8 3 a b c = a 2*b 3*c 3 + a 3*b 2*c 3 + a 3*b 3*c 2 := by
  simp only [coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false, add_zero, zero_add]
  ring

theorem coeff9 (a b c : ℕ → ℝ) :
    coeff 9 3 a b c = a 3*b 3*c 3 := by
  simp only [coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false, add_zero, zero_add]


theorem at_point :
    M 3 rows 3 2 1 =
      !![137/9, 85/4, 32; 31/6, 15/2, 27/2; 1, 3/2, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [M, rows, grad, dx, dy, dz, coeff7, coeff8, coeff9, term, dterm, Nat.factorial]

theorem negative_det : (M 3 rows 3 2 1).det = -(1/4 : ℝ) := by
  rw [at_point, Matrix.det_fin_three]
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem counterexample : ¬ Claim3 := by
  intro h
  have htn := h 3 (by decide) 3 2 1 (by norm_num) (by norm_num) (by norm_num)
    rows rows_valid.1 rows_valid.2
  have hd := htn 3 (by decide) (by decide) id id monotone_id monotone_id
  rw [Matrix.submatrix_id_id, negative_det] at hd
  norm_num at hd

#print axioms at_point
#print axioms negative_det
#print axioms counterexample

end KlemesGradient
end
