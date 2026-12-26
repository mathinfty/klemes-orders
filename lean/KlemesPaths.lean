/-
Monotone paths and the optimal cubic estimate. Lean 4.24.0 / Mathlib v4.24.0.
Self-contained project source. No project .olean files are imported.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.List.Sort
import Mathlib.Order.Zorn
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/- ======== 01   KLBasic ======== -/

/-!
# The two orders of I. Klemeš (arXiv:0806.2686)

A list is a vector with multiplicities. No ordering and no positivity
conditions are built into the definitions.
-/

noncomputable section
namespace KL
open Polynomial

def psi (t u : ℝ) : ℝ := if u ≤ t then u else t * (1 + Real.log (u/t))

def Psi (x : List ℝ) (t : ℝ) : ℝ := (x.map (psi t)).sum

def NN (x : List ℝ) : Prop := ∀ u ∈ x, 0 ≤ u

def L (x y : List ℝ) : Prop := ∀ t : ℝ, 0 < t → Psi x t ≤ Psi y t

def P (r : ℕ) (x : ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (r+1), C (x^i/(i.factorial : ℝ)) * X^i

def dP (r : ℕ) (x : ℝ) : ℝ[X] := X * P (r-1) x

def Pos (A : ℝ[X]) : Prop := ∀ k, 0 ≤ A.coeff k

def gen (r : ℕ) (x : List ℝ) : ℝ[X] := (x.map (P r)).prod

def F (k r : ℕ) (x : List ℝ) : ℝ := (gen r x).coeff k

def FOrder (x y : List ℝ) : Prop := ∀ r : ℕ, 1 ≤ r → ∀ k : ℕ, F k r x ≤ F k r y

end KL
end

/- ======== 02   KLBarrier ======== -/

/-!
# A one-exception bound for the Klemeš order

The slope of each summand changes by at most a logarithmic increment.
Counting the summands contributing the full increment rules out a negative
valley in the gap. This avoids differentiating at the knots a second time.
-/

noncomputable section
namespace KL
open Set Real Filter Topology

lemma psi_lt {t u : ℝ} (ht : 0 < t) (hu : t < u) : psi t u < u := by
  have h : 1 < u / t := (one_lt_div ht).mpr hu
  have hl := Real.log_lt_sub_one_of_pos (lt_trans zero_lt_one h) h.ne'
  rw [psi, if_neg hu.not_ge]
  conv_rhs => rw [← mul_div_cancel₀ u ht.ne']
  exact mul_lt_mul_of_pos_left (by linarith) ht

lemma psi_le {t u : ℝ} (ht : 0 < t) : psi t u ≤ u := by
  rcases le_or_gt u t with hu | hu
  · simp [psi, hu]
  exact (psi_lt ht hu).le

lemma continuous_psi {t : ℝ} (ht : 0 < t) : Continuous (psi t) := by
  have hmax : Continuous (fun u : ℝ => Real.log (max u t)) :=
    (continuous_id'.max continuous_const).log (fun _ => (ht.trans_le (le_max_right _ _)).ne')
  have h : Continuous (fun u : ℝ =>
      min u t + t * (Real.log (max u t) - Real.log t)) :=
    (continuous_id'.min continuous_const).add (continuous_const.mul (hmax.sub continuous_const))
  apply h.congr
  intro u
  rcases le_or_gt u t with hu | hu
  · simp [psi, hu]
  · rw [min_eq_right hu.le, max_eq_left hu.le, psi, if_neg hu.not_ge,
        Real.log_div (ht.trans hu).ne' ht.ne']
    ring

private def linearLog (u t : ℝ) := t * (1 + Real.log u) - t * Real.log t

private lemma psi_eq_linearLog {t u : ℝ} (hu : 0 < u) (htu : t ≤ u) :
    psi t u = linearLog u t := by
  rcases htu.eq_or_lt with heq | hlt
  · subst t
    simp [psi, linearLog]
    ring
  by_cases ht : t = 0
  · simp [psi, linearLog, ht, hu.not_ge]
  rw [psi, if_neg hlt.not_ge, linearLog, Real.log_div hu.ne' ht]
  ring

private lemma psi_contTime {u : ℝ} (_hu : 0 ≤ u) :
    ContinuousOn (fun t => psi t u) (Ici 0) := by
  have hmin : Continuous (fun t : ℝ => min t u) := continuous_id'.min continuous_const
  have h : Continuous (fun t : ℝ => linearLog u (min t u)) :=
    (hmin.mul continuous_const).sub (Real.continuous_mul_log.comp hmin)
  apply h.continuousOn.congr
  intro t ht
  change psi t u = linearLog u (min t u)
  rcases le_or_gt u t with hle | hlt
  · rw [min_eq_right hle, psi, if_pos hle, linearLog]
    ring
  · rw [min_eq_left hlt.le]
    exact psi_eq_linearLog (lt_of_le_of_lt ht hlt) hlt.le

def slopeTerm (t u : ℝ) := if t < u then Real.log u - Real.log t else 0

private lemma psi_derivTime {t u : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => psi s u) (slopeTerm t u) t := by
  have hh : HasDerivAt (linearLog u) (Real.log u - Real.log t) t :=
    (((hasDerivAt_id' t).mul_const (1 + Real.log u)).fun_sub
      (Real.hasDerivAt_mul_log ht.ne')).congr_deriv (by ring)
  rcases lt_trichotomy t u with htu | heq | hut
  · rw [slopeTerm, if_pos htu]
    apply hh.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds htu] with s hs
    exact psi_eq_linearLog (ht.trans htu) (le_of_lt hs)
  · subst u
    simp only [slopeTerm, lt_self_iff_false, ↓reduceIte, sub_self] at hh ⊢
    have hleft : HasDerivWithinAt (fun s => psi s t) 0 (Iic t) t :=
      hh.hasDerivWithinAt.congr (fun _ hs => psi_eq_linearLog ht hs)
        (psi_eq_linearLog ht le_rfl)
    have hright : HasDerivWithinAt (fun s => psi s t) 0 (Ici t) t :=
      (hasDerivAt_const t t).hasDerivWithinAt.congr
        (fun _ hs => if_pos (show t ≤ _ from hs)) (if_pos le_rfl)
    exact (hleft.union hright).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [slopeTerm, if_neg hut.not_gt]
    apply (hasDerivAt_const t u).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hut] with s hs
    exact if_pos (le_of_lt hs)

def slopeSum (x : List ℝ) (t : ℝ) := (x.map (slopeTerm t)).sum

lemma Psi_derivTime (x : List ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Psi x) (slopeSum x t) t := by
  induction x with
  | nil => exact hasDerivAt_const _ _
  | cons u x ih => exact (psi_derivTime ht (u := u)).fun_add ih

lemma Psi_contTime {x : List ℝ} (hx : NN x) :
    ContinuousOn (Psi x) (Ici 0) := by
  induction x with
  | nil => exact continuousOn_const
  | cons u x ih =>
    obtain ⟨hu, hx⟩ := List.forall_mem_cons.mp hx
    exact (psi_contTime hu).add (ih hx)

lemma Psi_zero {x : List ℝ} (hx : NN x) : Psi x 0 = 0 := by
  induction x with
  | nil => rfl
  | cons u x ih =>
    obtain ⟨hu, hx⟩ := List.forall_mem_cons.mp hx
    change psi 0 u + Psi x 0 = 0
    rw [ih hx, add_zero]
    rcases hu.eq_or_lt with heq | hpos
    · subst u
      simp [psi]
    · simp [psi, hpos.not_ge]

lemma Psi_sumBound (x : List ℝ) {t : ℝ} (ht : 0 < t) : Psi x t ≤ x.sum := by
  induction x with
  | nil => exact le_rfl
  | cons u x ih => exact add_le_add (psi_le ht) ih

private lemma Psi_whole {x : List ℝ} {t : ℝ} (h : ∀ u ∈ x, u ≤ t) :
    Psi x t = x.sum := by
  induction x with
  | nil => rfl
  | cons u x ih =>
    obtain ⟨hu, hx⟩ := List.forall_mem_cons.mp h
    change psi t u + Psi x t = u + x.sum
    rw [ih hx, psi, if_pos hu]

private def above (x : List ℝ) (s : ℝ) : ℕ :=
  (x.filter fun u => decide (s < u)).length

private def atLeast (x : List ℝ) (s : ℝ) : ℕ :=
  (x.filter fun u => decide (s ≤ u)).length

private lemma above_le (x : List ℝ) (s : ℝ) : above x s ≤ atLeast x s := by
  induction x with
  | nil => exact le_rfl
  | cons u x ih =>
    unfold above atLeast at *
    rcases lt_trichotomy s u with h | h | h
    · simpa [List.filter_cons, h, h.le]
    · subst u
      simp
      omega
    · simpa [List.filter_cons, h.not_ge, h.not_gt]

private lemma threshold_counts (x : List ℝ) {a d M : ℝ} (had : a < d) :
    above x d ≤ atLeast x M + (x.filter fun u => decide (a < u ∧ u < M)).length := by
  induction x with
  | nil => exact le_rfl
  | cons u x ih =>
    unfold above atLeast at *
    by_cases hdu : d < u
    · by_cases hum : u < M
      · simp only [List.filter_cons, decide_eq_true_eq, if_pos hdu, if_neg hum.not_ge,
          if_pos (And.intro (had.trans hdu) hum), List.length_cons]
        omega
      · have hn : ¬ (a < u ∧ u < M) := fun h => hum h.2
        simp only [List.filter_cons, decide_eq_true_eq, if_pos hdu,
          if_pos (le_of_not_gt hum), if_neg hn, List.length_cons]
        omega
    · simp only [List.filter_cons, decide_eq_true_eq, if_neg hdu]
      split_ifs <;> (try simp only [List.length_cons]) <;> omega

private lemma slope_nonneg (x : List ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ slopeSum x t := by
  induction x with
  | nil => exact le_rfl
  | cons u x ih =>
    change 0 ≤ slopeTerm t u + slopeSum x t
    refine add_nonneg ?_ ih
    rw [slopeTerm]
    split
    · exact sub_nonneg.mpr (Real.log_le_log ht (by order))
    · exact le_rfl

private lemma slope_zero {x : List ℝ} {t : ℝ} (h : ∀ u ∈ x, u ≤ t) :
    slopeSum x t = 0 := by
  induction x with
  | nil => rfl
  | cons u x ih =>
    obtain ⟨hu, hx⟩ := List.forall_mem_cons.mp h
    change slopeTerm t u + slopeSum x t = 0
    rw [ih hx, slopeTerm, if_neg hu.not_gt, add_zero]

private lemma slope_bounds (x : List ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    (atLeast x t : ℝ) * (Real.log t - Real.log s) ≤ slopeSum x s - slopeSum x t ∧
    slopeSum x s - slopeSum x t ≤ (above x s : ℝ) * (Real.log t - Real.log s) := by
  induction x with
  | nil => simp [atLeast, above, slopeSum]
  | cons u x ih =>
    obtain ⟨lo, hi⟩ := ih
    have hpos := Real.log_lt_log hs hst
    change (atLeast (u :: x) t : ℝ) * _ ≤
        (slopeTerm s u + slopeSum x s) - (slopeTerm t u + slopeSum x t) ∧
        (slopeTerm s u + slopeSum x s) - (slopeTerm t u + slopeSum x t) ≤
        (above (u :: x) s : ℝ) * _
    unfold above atLeast at *
    by_cases hus : s < u
    · rcases lt_trichotomy t u with htu | htu | htu
      · simp [hus, htu, htu.le, slopeTerm]
        constructor <;> linarith
      · subst u
        simp [hst, slopeTerm]
        constructor <;> linarith
      · have hlu := Real.log_lt_log hs hus
        have hru := Real.log_lt_log (hs.trans hus) htu
        simp [hus, htu.not_ge, htu.not_gt, slopeTerm]
        constructor <;> linarith
    · have hut : u < t := lt_of_le_of_lt (le_of_not_gt hus) hst
      simp [hus, hut.not_ge, hut.not_gt, slopeTerm]
      constructor <;> linarith

private lemma slope_comparison (x y : List ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hc : above x s ≤ atLeast y t) :
    slopeSum x s - slopeSum x t ≤ slopeSum y s - slopeSum y t := by
  exact (slope_bounds x hs hst).2.trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
      (sub_nonneg.mpr (Real.log_le_log hs hst.le))).trans (slope_bounds y hs hst).1)

private lemma no_reversal {z y : List ℝ} {a d c M : ℝ} (ha : 0 ≤ a)
    (had : a < d) (hdc : d < c) (hcm : c < M) (hM : ∀ u ∈ y, u ≤ M)
    (hcount : (z.filter fun u => decide (a < u ∧ u < M)).length ≤ 1)
    (hneg : slopeSum y d - slopeSum z d < 0)
    (hpos : 0 < slopeSum y c - slopeSum z c) : False := by
  have hd := lt_of_le_of_lt ha had
  have hc := hd.trans hdc
  by_cases h : above y c ≤ atLeast z M
  · have hcmp := slope_comparison y z hc hcm h
    rw [slope_zero hM] at hcmp
    linarith only [hcmp, slope_nonneg z (hc.trans hcm), hpos]
  · have hv := threshold_counts z (M := M) had
    have hc' : above z d ≤ atLeast y c := by
      have hab := above_le y c
      omega
    have hcmp := slope_comparison z y hd hdc hc'
    linarith only [hcmp, hneg, hpos]

/-- Controlling the order up to a threshold suffices if at most one entry
of the lower vector lies strictly between the threshold and an upper bound
for the entries of the upper vector. -/
theorem barrier {z y : List ℝ} {a M : ℝ} (hz : NN z) (hy : NN y) (ha : 0 ≤ a)
    (hM : ∀ u ∈ y, u ≤ M) (hs : z.sum ≤ y.sum)
    (hsmall : ∀ t : ℝ, 0 < t → t ≤ a → Psi z t ≤ Psi y t)
    (hcount : (z.filter fun u => decide (a < u ∧ u < M)).length ≤ 1) : L z y := by
  intro t ht
  have large (s : ℝ) (hs' : 0 < s) (hMs : M ≤ s) : Psi z s ≤ Psi y s := by
    rw [Psi_whole (x := y) (t := s) (fun u hu => (hM u hu).trans hMs)]
    exact (Psi_sumBound z hs').trans hs
  rcases le_or_gt t a with hta | hat
  · exact hsmall t ht hta
  rcases le_or_gt M t with hMt | htM
  · exact large t ht hMt
  have hleft : Psi z a ≤ Psi y a := by
    rcases ha.eq_or_lt with heq | hp
    · subst a
      rw [Psi_zero hz, Psi_zero hy]
    · exact hsmall a hp le_rfl
  have hright := large M (ht.trans htM) le_rfl
  by_contra! hbad
  let H := fun v => Psi y v - Psi z v
  let H' := fun v => slopeSum y v - slopeSum z v
  have hcont : ContinuousOn H (Ici 0) := (Psi_contTime hy).sub (Psi_contTime hz)
  have hderiv (v : ℝ) (hv : 0 < v) : HasDerivAt H (H' v) v :=
    (Psi_derivTime y hv).fun_sub (Psi_derivTime z hv)
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_eq_slope H H' hat
    (hcont.mono (fun _ hv => ha.trans hv.1))
    (fun v hv => hderiv v (lt_of_le_of_lt ha hv.1))
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope H H' htM
    (hcont.mono (fun _ hv => ht.le.trans hv.1))
    (fun v hv => hderiv v (ht.trans hv.1))
  have hn : H' d < 0 := by
    rw [hd']
    exact div_neg_of_neg_of_pos (by unfold H; linarith) (sub_pos.mpr hat)
  have hp : 0 < H' c := by
    rw [hc']
    exact div_pos (by unfold H; linarith) (sub_pos.mpr htM)
  exact no_reversal ha hd.1 (hd.2.trans hc.1) hc.2 hM hcount hn hp

end KL

#print axioms KL.barrier
end

/- ======== 03   KLLists ======== -/

/-!
# Order, permutation and finite threshold arguments
-/

noncomputable section
namespace KL
open List

variable {x y z w : List ℝ} {a b c t : ℝ}

def sqSum (x : List ℝ) : ℝ := (x.map (fun u => u^2)).sum

@[simp] lemma nn_nil : NN [] := by simp [NN]
@[simp] lemma nn_cons : NN (a :: x) ↔ 0 ≤ a ∧ NN x := by simp [NN]
@[simp] lemma nn_append : NN (x ++ y) ↔ NN x ∧ NN y := by
  simp [NN, or_imp, forall_and]
lemma NN.repl (ha : 0 ≤ a) (m : ℕ) : NN (replicate m a) := by
  intro u hu
  obtain ⟨_,rfl⟩ := mem_replicate.mp hu
  exact ha

lemma NN.perm (h : NN x) (p : x ~ y) : NN y :=
  fun u hu => h u (p.mem_iff.mpr hu)

lemma psi_perm (p : x ~ y) (t : ℝ) : Psi x t = Psi y t := (p.map _).sum_eq

lemma sq_perm (p : x ~ y) : sqSum x = sqSum y := (p.map _).sum_eq

lemma gen_perm (p : x ~ y) (r : ℕ) : gen r x = gen r y := (p.map _).prod_eq

lemma L.perm (h : L x y) (p : x ~ z) (q : y ~ w) : L z w := by
  intro t ht
  rw [← psi_perm p, ← psi_perm q]
  exact h t ht

lemma FOrder.perm (h : FOrder x y) (p : x ~ z) (q : y ~ w) : FOrder z w := by
  intro r hr k
  unfold F
  rw [← gen_perm p, ← gen_perm q]
  exact h r hr k

lemma FOrder.trans (h : FOrder x y) (g : FOrder y z) : FOrder x z :=
  fun r hr k => (h r hr k).trans (g r hr k)

lemma FOrder.refl (x : List ℝ) : FOrder x x := fun _ _ _ => le_rfl

@[simp] lemma psi_cons (a : ℝ) (x : List ℝ) (t : ℝ) :
    Psi (a :: x) t = psi t a + Psi x t := by simp [Psi]
@[simp] lemma psi_append (x y : List ℝ) (t : ℝ) :
    Psi (x ++ y) t = Psi x t + Psi y t := by simp [Psi]
@[simp] lemma psi_repl (m : ℕ) (a t : ℝ) : Psi (replicate m a) t = m * psi t a := by
  simp [Psi, nsmul_eq_mul]
@[simp] lemma gen_cons (r : ℕ) (a : ℝ) (x : List ℝ) :
    gen r (a :: x) = P r a * gen r x := by simp [gen]
@[simp] lemma gen_append (r : ℕ) (x y : List ℝ) :
    gen r (x ++ y) = gen r x * gen r y := by simp [gen]
@[simp] lemma gen_repl (r m : ℕ) (a : ℝ) :
    gen r (replicate m a) = P r a ^ m := by simp [gen]

lemma L.tail (h : L (a :: x) (a :: y)) : L x y := by
  intro t ht
  simpa using h t ht

lemma Psi_eq_sum (h : ∀ u ∈ x, u ≤ t) : Psi x t = x.sum := by
  have hm : x.map (psi t) = x := by
    refine (map_congr_left (g := id) (f := psi t) (l := x) ?_).trans (map_id _)
    intro u hu
    simp [psi, h u hu]
  exact congrArg List.sum hm

lemma L.sum_le (h : L x y) (hx : NN x) (hy : NN y) : x.sum ≤ y.sum := by
  let t := 1 + x.sum + y.sum
  have hs := List.sum_nonneg hx
  have ht := List.sum_nonneg hy
  have h₁ : ∀ u ∈ x, u ≤ t := fun u hu => (List.single_le_sum hx u hu).trans (by
    unfold t; linarith)
  have h₂ : ∀ u ∈ y, u ≤ t := fun u hu => (List.single_le_sum hy u hu).trans (by
    unfold t; linarith)
  rw [← Psi_eq_sum h₁, ← Psi_eq_sum h₂]
  exact h t (by unfold t; linarith)

/-- Choose a largest entry satisfying an arbitrary predicate. -/
lemma peak (p : ℝ → Prop) (h : ∃ u ∈ x, p u) :
    ∃ a ∈ x, p a ∧ ∀ u ∈ x, p u → u ≤ a := by
  classical
  let s := x.toFinset.filter p
  obtain ⟨u,hu,hp⟩ := h
  have hs : s.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨mem_toFinset.mpr hu,hp⟩⟩
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image s id hs
  obtain ⟨hax,hpa⟩ := Finset.mem_filter.mp ha
  exact ⟨a,mem_toFinset.mp hax,hpa,fun v hv hpv =>
    hmax v (Finset.mem_filter.mpr ⟨mem_toFinset.mpr hv,hpv⟩)⟩

lemma peak_split (p : ℝ → Prop) (h : ∃ u ∈ x, p u) :
    ∃ a w, x ~ a :: w ∧ p a ∧ ∀ u ∈ w, p u → u ≤ a := by
  obtain ⟨a,ha,hpa,hm⟩ := peak p h
  have hp := perm_cons_erase ha
  exact ⟨a,_,hp,hpa,fun u hu => hm u (hp.mem_iff.mpr (mem_cons_of_mem _ hu))⟩

lemma largest (h : x ≠ []) : ∃ a w, x ~ a :: w ∧ ∀ u ∈ w, u ≤ a := by
  obtain ⟨v,hv⟩ := exists_mem_of_ne_nil _ h
  obtain ⟨a,w,p,_,hm⟩ := peak_split (fun _ => True) (x := x) ⟨v,hv,trivial⟩
  exact ⟨a,w,p,fun u hu => hm u hu trivial⟩

/-- Isolate all copies of the largest positive coordinate below a cut. -/
lemma bunch (p : ℝ → Prop) (h : ∃ u ∈ x, 0 < u ∧ p u) :
    ∃ (a : ℝ) (m : ℕ) (w : List ℝ), 0 < a ∧ p a ∧ 0 < m ∧
      (x ~ replicate m a ++ w) ∧ ∀ u ∈ w, p u → u < a := by
  obtain ⟨a,ha,⟨h0,hp⟩,hm⟩ := peak (fun u => 0 < u ∧ p u) h
  let f := fun u : ℝ => decide (u = a)
  have he : x.filter f = replicate (x.filter f).length a := by
    apply eq_replicate_of_mem
    intro u hu
    simpa [f] using (mem_filter.mp hu).2
  have hl : 0 < (x.filter f).length := length_pos_iff.mpr <|
    ne_nil_of_mem (show a ∈ x.filter f from mem_filter.mpr ⟨ha, by simp [f]⟩)
  refine ⟨a,_,x.filter (fun u => !f u),h0,hp,hl,?_,?_⟩
  · exact (filter_append_perm f x).symm.trans
      (List.Perm.append_right _ (he ▸ (List.Perm.refl _) : x.filter f ~ replicate (x.filter f).length a))
  · intro u hu hpu
    obtain ⟨hux,hu'⟩ := mem_filter.mp hu
    have hne : u ≠ a := by simpa [f] using hu'
    rcases le_or_gt u 0 with hle|hpos
    · exact hle.trans_lt h0
    exact lt_of_le_of_ne (hm u hux ⟨hpos,hpu⟩) hne

lemma threshold_step (p : ℝ → Prop) (h : ∀ u ∈ w, p u → u < a)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ δ ∧ ∀ u ∈ w, p u → u ≤ a-t := by
  by_cases hw : ∃ u ∈ w, p u
  · obtain ⟨b,hb,hpb,hm⟩ := peak p hw
    refine ⟨min δ (a-b), lt_min hδ (sub_pos.mpr (h b hb hpb)), min_le_left _ _, ?_⟩
    intro u hu hp
    exact (hm u hu hp).trans (by linarith [min_le_right δ (a-b)])
  · exact ⟨δ,hδ,le_rfl,fun u hu hp => False.elim (hw ⟨u,hu,hp⟩)⟩

lemma psi_log (ht : 0 < t) (hu : t ≤ a) :
    psi t a = t * (1 + Real.log a - Real.log t) := by
  rcases hu.eq_or_lt with he|hlt
  · rw [he]
    simp [psi]
  · rw [psi, if_neg (not_le.mpr hlt), Real.log_div (ht.trans hlt).ne' ht.ne']
    ring

end KL
end

/- ======== 04   KLGeometry ======== -/

/-!
# Consequences of the barrier lemma

A product-preserving deformation is invisible to all sufficiently small
thresholds. The larger thresholds are controlled by the total sum and
a count of the entries between the cut and the target maximum.
-/

noncomputable section
namespace KL
open List

variable {x y z w : List ℝ} {a b c t d M B C : ℝ} {m : ℕ}

/-- All entries except the head are out of the open interval. -/
lemma at_most_one (b : ℝ) (h : ∀ u ∈ w, u < M → u ≤ a) :
    ((b :: w).filter fun u => decide (a < u ∧ u < M)).length ≤ 1 := by
  have h0 : (w.filter fun u => decide (a < u ∧ u < M)) = [] := by
    apply filter_eq_nil_iff.mpr
    intro u hu hh
    obtain ⟨h₁,h₂⟩ := of_decide_eq_true hh
    exact h₁.not_ge (h u hu h₂)
  rw [filter_cons, h0]
  split <;> simp

lemma cut_repl (h : ∀ u ∈ w, u < M → u ≤ a) (m : ℕ) :
    ∀ u ∈ replicate m a ++ w, u < M → u ≤ a := by
  intro u hu hM
  rcases mem_append.mp hu with hu|hu
  · obtain ⟨_,rfl⟩ := mem_replicate.mp hu
    exact le_rfl
  exact h u hu hM

lemma cut_large (hc : M ≤ c) (h : ∀ u ∈ w, u < M → u ≤ a) :
    ∀ u ∈ c :: w, u < M → u ≤ a := by
  intro u hu hM
  rcases mem_cons.mp hu with rfl|hu
  · exact False.elim (hM.not_ge hc)
  exact h u hu hM

/-- Preservation of the small-threshold tests for two levels. -/
lemma preserve2 (w : List ℝ) (ht : 0 < t) (htd : t ≤ d) (hda : d ≤ a)
    (hac : a ≤ c) (haC : a ≤ C) (he : C = c*(a/d)^m) :
    Psi (C :: (replicate m d ++ w)) t = Psi (c :: (replicate m a ++ w)) t := by
  have hd := ht.trans_le htd
  have ha := hd.trans_le hda
  have hlog : Real.log C = Real.log c + m*(Real.log a - Real.log d) := by
    rw [he, Real.log_mul (ha.trans_le hac).ne' (by positivity), Real.log_pow,
      Real.log_div ha.ne' hd.ne']
  simp only [psi_cons, psi_append, psi_repl, psi_log ht htd, psi_log ht (htd.trans hda),
    psi_log ht (htd.trans (hda.trans hac)), psi_log ht (htd.trans (hda.trans haC)), hlog]
  ring

/-- Preservation of the small-threshold tests for three levels. -/
lemma preserve3 (w : List ℝ) (ht : 0 < t) (htd : t ≤ d) (hda : d ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (haB : a ≤ B) (hBC : B ≤ C)
    (he : B*C = b*c*(a/d)^m) :
    Psi (B :: C :: (replicate m d ++ w)) t = Psi (b :: c :: (replicate m a ++ w)) t := by
  have hd := ht.trans_le htd
  have ha := hd.trans_le hda
  have hb := ha.trans_le hab
  have hB := ha.trans_le haB
  have hlog : Real.log B + Real.log C = Real.log b + Real.log c +
      m*(Real.log a - Real.log d) := by
    rw [← Real.log_mul hB.ne' (hB.trans_le hBC).ne', he,
      Real.log_mul (mul_pos hb (hb.trans_le hbc)).ne' (by positivity),
      Real.log_mul hb.ne' (hb.trans_le hbc).ne', Real.log_pow, Real.log_div ha.ne' hd.ne']
  have hta := htd.trans hda
  simp only [psi_cons, psi_append, psi_repl, psi_log ht htd, psi_log ht hta,
    psi_log ht (hta.trans hab), psi_log ht (hta.trans (hab.trans hbc)),
    psi_log ht (hta.trans haB), psi_log ht (hta.trans (haB.trans hBC))]
  linarith only [congrArg (fun v : ℝ => t*v) hlog]

lemma below_sum (hy : M ∈ y) :
    ∀ t : ℝ, 0 < t → t < M → Psi y t < y.sum := by
  intro t ht hM
  have hn : (y.map (psi t)).sum < (y.map id).sum :=
    List.sum_lt_sum (psi t) id (fun _ _ => psi_le ht) ⟨M,hy,psi_lt ht hM⟩
  simpa [Psi] using hn

/-- Equal sums force the maximum of the lower vector to be at least
the maximum of the upper vector. -/
lemma large_entry (hz : NN z) (hl : L z y) (hs : z.sum = y.sum)
    (hn : z ≠ []) (hy : M ∈ y) (hmiss : M ∉ z) :
    ∃ c ∈ z, M < c := by
  obtain ⟨v,hv⟩ := exists_mem_of_ne_nil _ hn
  obtain ⟨c,hc,_,hm⟩ := peak (x := z) (fun _ => True) ⟨v,hv,trivial⟩
  refine ⟨c,hc,?_⟩
  rcases lt_trichotomy c M with hlt|he|hgt
  · let t := (c+M)/2
    have ht : 0 < t := by unfold t; linarith [hz c hc]
    have hcut : ∀ u ∈ z, u ≤ t := fun u hu => (hm u hu trivial).trans (by unfold t; linarith)
    have hbad := (hl t ht).trans_lt (below_sum hy t ht (by unfold t; linarith))
    rw [Psi_eq_sum hcut, hs] at hbad
    exact False.elim (lt_irrefl _ hbad)
  · exact False.elim (hmiss (he ▸ hc))
  exact hgt

lemma small_entry (hs : z.sum = y.sum) (hlen : z.length = y.length)
    (hc : c ∈ z) (hmc : M < c) (hM : ∀ u ∈ y, u ≤ M) :
    ∃ b ∈ z, b < M := by
  by_contra! h
  have hlt : (z.map (fun _ => M)).sum < (z.map id).sum :=
    List.sum_lt_sum _ _ h ⟨c,hc,hmc⟩
  have hl : z.length • M < z.sum := by
    simpa [List.map_const'] using hlt
  rw [hs, hlen] at hl
  exact hl.not_ge (y.sum_le_card_nsmul M hM)

/-- Isolate a largest coordinate strictly below M and one coordinate
above M. All other small coordinates are at most the selected b. -/
lemma straddle (hz : NN z) (hl : L z y) (hs : z.sum = y.sum)
    (hlen : z.length = y.length) (hM : ∀ u ∈ y, u ≤ M) (hy : M ∈ y) (hmiss : M ∉ z) :
    ∃ b c w, z ~ b :: c :: w ∧ b < M ∧ M < c ∧ ∀ u ∈ w, u < M → u ≤ b := by
  have hn : z ≠ [] := length_pos_iff.mp (by
    rw [hlen]; exact length_pos_iff.mpr (ne_nil_of_mem hy))
  obtain ⟨c,hc,hmc⟩ := large_entry hz hl hs hn hy hmiss
  obtain ⟨b,w,hp,hb,hbound⟩ :=
    peak_split (fun u => u < M) (small_entry hs hlen hc hmc hM)
  have hcw : c ∈ w := (mem_cons.mp (hp.mem_iff.mp hc)).resolve_left (hb.trans hmc).ne'
  have hq := perm_cons_erase hcw
  exact ⟨b,c,_,hp.trans (hq.cons b),hb,hmc,
    fun u hu => hbound u (hq.mem_iff.mpr (mem_cons_of_mem _ hu))⟩

end KL
end

/- ======== 05   KLPrinciple ======== -/

/-!
# A local-to-global principle for symmetric preorders

The class only assumes closed upper sets in each finite dimension.
A single relation is defined on lists of all lengths, and the
conclusion will only be needed on nonnegative lists of equal length.
-/

noncomputable section
namespace KL
open List Set

/-- Four types of local deformations and the algebraic and topological
operations under which to close them. -/
structure RespectsMoves (R : List ℝ → List ℝ → Prop) : Prop where
  refl : ∀ x, R x x
  trans : ∀ {x y z}, R x y → R y z → R x z
  perm : ∀ {x y z w}, R x y → x ~ z → y ~ w → R z w
  append : ∀ {x y w}, R x y → NN w → R (x ++ w) (y ++ w)
  closed : ∀ (x : List ℝ) (n : ℕ), IsClosed {v : Fin n → ℝ | R x (List.ofFn v)}
  first : ∀ {c δ : ℝ}, 0 ≤ c → 0 ≤ δ → R [c] [c+δ]
  second : ∀ {b c δ : ℝ}, 0 ≤ b → 0 ≤ δ → b+δ ≤ c-δ → R [b,c] [b+δ,c-δ]
  third : ∀ {a c δ : ℝ} {m : ℕ} {C : ℝ → ℝ},
    0 < m → 0 < δ → δ < a → C 0 = c →
    (∀ t ∈ Icc (0:ℝ) δ, a ≤ C t ∧ HasDerivAt C ((m:ℝ)*C t/(a-t)) t) →
    R (c :: replicate m a) (C δ :: replicate m (a-δ))
  fourth : ∀ {a b c δ : ℝ} {m : ℕ} {B C : ℝ → ℝ},
    0 < m → 0 < δ → δ < a → B 0 = b → C 0 = c →
    (∀ t ∈ Icc (0:ℝ) δ, a ≤ B t ∧ B t < C t ∧
      HasDerivAt B ((m:ℝ)*B t*(C t-(a-t))/((a-t)*(C t-B t))) t ∧
      HasDerivAt C (-(m:ℝ)*C t*(B t-(a-t))/((a-t)*(C t-B t))) t) →
    R (b :: c :: replicate m a) (B δ :: C δ :: replicate m (a-δ))

def Motion (x y : List ℝ) : Prop :=
  ∀ R : List ℝ → List ℝ → Prop, RespectsMoves R → R x y

variable {x y z w : List ℝ} {a b c δ : ℝ} {m : ℕ} {B C : ℝ → ℝ}

lemma Motion.refl (x : List ℝ) : Motion x x := fun _ h => h.refl x

lemma Motion.trans (h : Motion x y) (g : Motion y z) : Motion x z :=
  fun _ r => r.trans (h _ r) (g _ r)

lemma Motion.perm (h : Motion x y) (p : x ~ z) (q : y ~ w) : Motion z w :=
  fun _ r => r.perm (h _ r) p q

lemma Motion.append (h : Motion x y) (hw : NN w) : Motion (x ++ w) (y ++ w) :=
  fun _ r => r.append (h _ r) hw

lemma Motion.cons (h : Motion x y) (ha : 0 ≤ a) : Motion (a :: x) (a :: y) :=
  (h.append (w := [a]) (by simp [ha])).perm perm_append_comm perm_append_comm

theorem motion1 (hc : 0 ≤ c) (hδ : 0 ≤ δ) : Motion [c] [c+δ] :=
  fun _ r => r.first hc hδ

theorem motion2 (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hc : b+δ ≤ c-δ) :
    Motion [b,c] [b+δ,c-δ] :=
  fun _ r => r.second hb hδ hc

theorem motion3 (hm : 0 < m) (hδ : 0 < δ) (hda : δ < a) (hC : C 0 = c)
    (h : ∀ t ∈ Icc (0:ℝ) δ, a ≤ C t ∧ HasDerivAt C ((m:ℝ)*C t/(a-t)) t) :
    Motion (c :: replicate m a) (C δ :: replicate m (a-δ)) :=
  fun _ r => r.third hm hδ hda hC h

theorem motion4 (hm : 0 < m) (hδ : 0 < δ) (hda : δ < a) (hB : B 0 = b) (hC : C 0 = c)
    (h : ∀ t ∈ Icc (0:ℝ) δ, a ≤ B t ∧ B t < C t ∧
        HasDerivAt B ((m:ℝ)*B t*(C t-(a-t))/((a-t)*(C t-B t))) t ∧
        HasDerivAt C (-(m:ℝ)*C t*(B t-(a-t))/((a-t)*(C t-B t))) t) :
    Motion (b :: c :: replicate m a) (B δ :: C δ :: replicate m (a-δ)) :=
  fun _ r => r.fourth hm hδ hda hB hC h

end KL
end

/- ======== 06   KLCompact ======== -/

/-!
# A compact extremum for the local-to-global principle

The feasible set consists of vectors of the initial length which improve
every preorder respecting the four motions and remain below a given vector in the L order.
It is a closed subset of a compact box. We maximize the sum and then
minimize the sum of squares on the maximizing set.
-/

noncomputable section
namespace KL
open Set List Polynomial

def Optimal (y z : List ℝ) : Prop :=
  NN z ∧ L z y ∧
  ∀ w : List ℝ, w.length = z.length → NN w → L w y → Motion z w →
    w.sum ≤ z.sum ∧ (w.sum = z.sum → sqSum z ≤ sqSum w)

private lemma continuous_sum_ofFn (n : ℕ) :
    Continuous (fun v : Fin n → ℝ => (List.ofFn v).sum) := by
  simp_rw [List.sum_ofFn]
  exact continuous_finset_sum _ (fun i _ => continuous_apply i)

lemma continuous_sum_map_ofFn (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun v : Fin n → ℝ => ((List.ofFn v).map f).sum) := by
  simp_rw [List.map_ofFn, List.sum_ofFn]
  exact continuous_finset_sum _ (fun i _ => hf.comp (continuous_apply i))

lemma closed_forall {α : Type} [TopologicalSpace α] {ι : Sort*}
    {p : α → ι → Prop} (h : ∀ i, IsClosed {v | p v i}) :
    IsClosed {v | ∀ i, p v i} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

private def feasible (n : ℕ) (x y : List ℝ) : Set (Fin n → ℝ) :=
  {v | NN (List.ofFn v) ∧ L (List.ofFn v) y ∧ Motion x (List.ofFn v)}

private lemma feasible_closed (n : ℕ) (x y : List ℝ) : IsClosed (feasible n x y) := by
  have hn : IsClosed {v : Fin n → ℝ | NN (List.ofFn v)} := by
    have he : {v : Fin n → ℝ | NN (List.ofFn v)} = {v | ∀ i, 0 ≤ v i} := by
      ext v
      simp [NN, List.mem_ofFn]
    rw [he]
    exact closed_forall (fun i => isClosed_le continuous_const (continuous_apply i))
  have hl : IsClosed {v : Fin n → ℝ | L (List.ofFn v) y} := by
    unfold L
    exact closed_forall (fun _t => closed_forall (fun ht =>
      isClosed_le (continuous_sum_map_ofFn n (continuous_psi ht)) continuous_const))
  have hf : IsClosed {v : Fin n → ℝ | Motion x (List.ofFn v)} := by
    unfold Motion
    exact closed_forall (fun _ => closed_forall (fun hr => hr.closed x n))
  unfold feasible
  rw [Set.setOf_and, Set.setOf_and]
  exact hn.inter (hl.inter hf)

private lemma feasible_compact (n : ℕ) (x : List ℝ) {y : List ℝ} (hy : NN y) :
    IsCompact (feasible n x y) := by
  have hb : IsCompact (Icc (0 : Fin n → ℝ) (fun _ => y.sum)) := isCompact_Icc
  refine hb.of_isClosed_subset (feasible_closed n x y) ?_
  intro v hv
  obtain ⟨hn, hl, _⟩ := hv
  have hm (i : Fin n) : v i ∈ List.ofFn v := List.mem_ofFn.mpr ⟨i,rfl⟩
  exact ⟨fun i => hn _ (hm i),
    fun i => (List.single_le_sum hn _ (hm i)).trans (hl.sum_le hn hy)⟩

private lemma ofFn_representation (w : List ℝ) {n : ℕ} (hw : w.length = n) :
    ∃ v : Fin n → ℝ, List.ofFn v = w := by
  subst n
  exact ⟨w.get, List.ofFn_get w⟩

theorem optimal_exists {x y : List ℝ} (hx : NN x) (hy : NN y) (h : L x y) :
    ∃ z : List ℝ, z.length = x.length ∧ Motion x z ∧ Optimal y z := by
  let S := feasible x.length x y
  have hc : IsCompact S := feasible_compact _ _ hy
  have hne : S.Nonempty := by
    refine ⟨x.get, ?_⟩
    change NN (List.ofFn x.get) ∧ L (List.ofFn x.get) y ∧ Motion x (List.ofFn x.get)
    rw [List.ofFn_get]
    exact ⟨hx, h, Motion.refl x⟩
  obtain ⟨u, hu, hmax⟩ := hc.exists_isMaxOn hne (continuous_sum_ofFn x.length).continuousOn
  let T := S ∩ {v | (List.ofFn v).sum = (List.ofFn u).sum}
  have htc : IsCompact T :=
    hc.inter_right (isClosed_eq (continuous_sum_ofFn _) continuous_const)
  have htn : T.Nonempty := ⟨u, hu, rfl⟩
  have hsq : Continuous (fun v : Fin x.length → ℝ => sqSum (List.ofFn v)) :=
    continuous_sum_map_ofFn _ (continuous_id'.pow 2)
  obtain ⟨v, ⟨hv, he⟩, hmin⟩ := htc.exists_isMinOn htn hsq.continuousOn
  change (List.ofFn v).sum = (List.ofFn u).sum at he
  obtain ⟨hvnn, hvl, hvf⟩ := hv
  refine ⟨List.ofFn v, List.length_ofFn, hvf, hvnn, hvl, ?_⟩
  intro w hw hwn hwl hwf
  obtain ⟨q, rfl⟩ := ofFn_representation w (hw.trans List.length_ofFn)
  have hq : q ∈ S := ⟨hwn, hwl, hvf.trans hwf⟩
  constructor
  · rw [he]
    exact hmax hq
  · intro heq
    have hqt : q ∈ T := ⟨hq, heq.trans he⟩
    exact hmin hqt

end KL

#print axioms KL.optimal_exists
end

/- ======== 07   KLFlow ======== -/

noncomputable section
namespace KL
open Set Filter Topology

/-!
# Short two-level and three-level deformations

A block of m equal coordinates at a is moved to a-t. In the case of
two levels the product stays fixed and the sum increases. In the case
of three levels both sum and product stay fixed, while the sum of squares
strictly decreases for t > 0. All formulas include t = 0. The initial
coincidence a = b (or a = c) is allowed.
-/

set_option maxHeartbeats 1200000

private lemma local_interval {a : ℝ} (ha : 0 < a) {P : ℝ → Prop}
    (hp : ∀ᶠ t in 𝓝 (0 : ℝ), P t) :
    ∃ δ : ℝ, 0 < δ ∧ δ < a ∧ ∀ t ∈ Icc (0:ℝ) δ, P t := by
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.mp hp
  refine ⟨min a ε / 2, half_pos (lt_min ha hε), ?_, ?_⟩
  · linarith [min_le_left a ε]
  · intro t ht
    apply hsub
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [min_le_right a ε, ht.2]

private def grow (m : ℕ) (a c t : ℝ) : ℝ := c * (a/(a-t))^m

private lemma grow_zero (m : ℕ) (a c : ℝ) (ha : 0 < a) :
    grow m a c 0 = c := by simp [grow, div_self ha.ne']

private lemma grow_deriv (m : ℕ) (a c t : ℝ) (ht : 0 < a-t) :
    HasDerivAt (grow m a c) ((m:ℝ) * grow m a c t / (a-t)) t := by
  have hq : HasDerivAt (fun s => a/(a-s)) (a/(a-t)^2) t := by
    convert (hasDerivAt_const t a).div ((hasDerivAt_id' t).const_sub a) ht.ne' using 1
    ring
  cases m with
  | zero =>
    unfold grow
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, zero_div]
    exact hasDerivAt_const t c
  | succ m =>
    convert ((hq.fun_pow (m+1)).const_mul c) using 1
    change ((↑(m+1 : ℕ) : ℝ) * (c * (a/(a-t))^(m+1))) / (a-t) = _
    rw [pow_succ, Nat.add_sub_cancel]
    field_simp

private def flowSum (m : ℕ) (b c t : ℝ) := b+c+(m:ℝ)*t

private def disc (m : ℕ) (a b c t : ℝ) :=
  flowSum m b c t ^ 2 - 4 * grow m a (b*c) t

private def lower (m : ℕ) (a b c t : ℝ) :=
  (flowSum m b c t - Real.sqrt (disc m a b c t)) / 2

private def upper (m : ℕ) (a b c t : ℝ) :=
  (flowSum m b c t + Real.sqrt (disc m a b c t)) / 2

private lemma sum_deriv (m : ℕ) (b c t : ℝ) :
    HasDerivAt (flowSum m b c) (m:ℝ) t := by
  exact (by simpa only [mul_one] using
    (((hasDerivAt_id' t).const_mul (m:ℝ)).const_add (b+c)))

private lemma disc_deriv (m : ℕ) (a b c t : ℝ) (ht : 0 < a-t) :
    HasDerivAt (disc m a b c)
      (2 * flowSum m b c t * (m:ℝ) - 4 * ((m:ℝ) * grow m a (b*c) t / (a-t))) t := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
    ((sum_deriv m b c t).fun_pow 2).sub ((grow_deriv m a (b*c) t ht).const_mul 4)

private lemma disc_zero (m : ℕ) (a b c : ℝ) (ha : 0 < a) :
    disc m a b c 0 = (c-b)^2 := by
  unfold disc
  rw [grow_zero m _ _ ha]
  unfold flowSum
  ring

private lemma root_zero (m : ℕ) (a b c : ℝ) (ha : 0 < a) (hbc : b < c) :
    lower m a b c 0 = b ∧ upper m a b c 0 = c := by
  unfold lower upper
  rw [disc_zero m _ _ _ ha, Real.sqrt_sq (sub_nonneg.mpr hbc.le)]
  unfold flowSum
  constructor <;> ring

private lemma root_algebra (m : ℕ) (a b c t : ℝ) (hD : 0 < disc m a b c t) :
    lower m a b c t + upper m a b c t = flowSum m b c t ∧
    lower m a b c t * upper m a b c t = grow m a (b*c) t ∧
    upper m a b c t - lower m a b c t = Real.sqrt (disc m a b c t) := by
  have hh := Real.sq_sqrt hD.le
  unfold lower upper
  refine ⟨?_, ?_, ?_⟩
  · ring
  · have he : Real.sqrt (disc m a b c t) ^ 2 =
        flowSum m b c t ^ 2 - 4 * grow m a (b*c) t := hh
    nlinarith only [he]
  · ring

private lemma root_derivs (m : ℕ) (a b c t : ℝ) (ht : 0 < a-t)
    (hD : 0 < disc m a b c t) :
    let B := lower m a b c
    let C := upper m a b c
    HasDerivAt B ((m:ℝ)*B t*(C t-(a-t))/((a-t)*(C t-B t))) t ∧
    HasDerivAt C (-(m:ℝ)*C t*(B t-(a-t))/((a-t)*(C t-B t))) t := by
  have hs := (disc_deriv m a b c t ht).sqrt hD.ne'
  have hU := sum_deriv m b c t
  obtain ⟨hsum, hprod, hdiff⟩ := root_algebra m a b c t hD
  have hpos : 0 < upper m a b c t - lower m a b c t :=
    hdiff.symm ▸ Real.sqrt_pos_of_pos hD
  constructor
  · convert ((hU.sub hs).div_const 2) using 1
    rw [← hdiff, ← hsum, ← hprod]
    field_simp
    ring
  · convert ((hU.add hs).div_const 2) using 1
    rw [← hdiff, ← hsum, ← hprod]
    field_simp
    ring

private lemma square_deriv {a m t : ℝ} {B C : ℝ → ℝ} (ht : 0 < a-t)
    (hgap : 0 < C t - B t)
    (hB : HasDerivAt B (m*B t*(C t-(a-t))/((a-t)*(C t-B t))) t)
    (hC : HasDerivAt C (-m*C t*(B t-(a-t))/((a-t)*(C t-B t))) t) :
    HasDerivAt (fun s => B s ^ 2 + C s ^ 2 + m*(a-s)^2)
      (-(2*m*(B t-(a-t))*(C t-(a-t))/(a-t))) t := by
  have hd := (((hasDerivAt_id' t).const_sub a).fun_pow 2).const_mul m
  convert (((hB.fun_pow 2).add (hC.fun_pow 2)).add hd) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

/-- Move m coordinates from a to a-t and preserve the product with c.
The gain in total sum is strictly positive at positive times and at most e. -/
theorem flow2 {a c : ℝ} {m : ℕ} {e : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hm : 0 < m) (he : 0 < e) :
    ∃ (C : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ δ < a ∧ C 0 = c ∧
      ∀ t ∈ Set.Icc (0:ℝ) δ, a ≤ C t ∧ C t = c*(a/(a-t))^m ∧
        HasDerivAt C ((m:ℝ)*C t/(a-t)) t ∧
        (0 < t → c + (m:ℝ)*a < C t + (m:ℝ)*(a-t)) ∧
        C t + (m:ℝ)*(a-t) ≤ c + (m:ℝ)*a + e := by
  let C := grow m a c
  have hzero : C 0 = c := grow_zero m a c ha
  have hcont : ContinuousAt C 0 :=
    (grow_deriv m a c 0 (by simpa using ha)).continuousAt
  have hsmall : ∀ᶠ t in 𝓝 (0:ℝ), C t < c + e :=
    hcont.eventually (gt_mem_nhds (by rw [hzero]; exact lt_add_of_pos_right _ he))
  obtain ⟨δ, hδ, hδa, hupper⟩ := local_interval ha hsmall
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hpos (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) : 0 < a-t := by linarith [ht.2]
  have hlower (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) : a ≤ C t := by
    have h1 : 1 ≤ a/(a-t) := (one_le_div (hpos t ht)).mpr (by linarith [ht.1])
    exact hac.trans (le_mul_of_one_le_right (ha.le.trans hac) (one_le_pow₀ h1))
  let W (s : ℝ) := C s + (m:ℝ)*(a-s)
  have hW (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) :
      HasDerivAt W ((m:ℝ)*C t/(a-t) + (m:ℝ)*(-1)) t :=
    (grow_deriv m a c t (hpos t ht)).add
      (((hasDerivAt_id' t).const_sub a).const_mul (m:ℝ))
  have inc : StrictMonoOn W (Icc (0:ℝ) δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hW t ht).continuousAt.continuousWithinAt)
    intro t ht
    have ht' := interior_subset ht
    rw [(hW t ht').deriv]
    rw [interior_Icc] at ht
    have hlt : (m:ℝ) < (m:ℝ)*C t/(a-t) :=
      (lt_div_iff₀ (hpos t ht')).mpr
        (mul_lt_mul_of_pos_left (by linarith [hlower t ht', ht.1]) hm')
    linarith
  refine ⟨C, δ, hδ, hδa, hzero, ?_⟩
  intro t ht
  refine ⟨hlower t ht, rfl, grow_deriv m a c t (hpos t ht), ?_, ?_⟩
  · intro ht0
    have hlt := inc (left_mem_Icc.mpr hδ.le) ht ht0
    simpa only [W, hzero, sub_zero] using hlt
  · linarith [hupper t ht, mul_nonneg hm'.le ht.1]

/-- Move m coordinates from a to a-t, preserving both the sum and product
with b,c. The two other coordinates stay on opposite sides of M, and
the sum of squares decreases strictly, including when a = b initially. -/
theorem flow3 {a b c M : ℝ} {m : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < M) (hc : M < c) (hm : 0 < m) :
    ∃ (B C : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ δ < a ∧ B 0 = b ∧ C 0 = c ∧
      ∀ t ∈ Set.Icc (0:ℝ) δ, a ≤ B t ∧ B t < M ∧ M < C t ∧
        B t + C t = b+c+(m:ℝ)*t ∧ B t*C t = b*c*(a/(a-t))^m ∧
        HasDerivAt B ((m:ℝ)*B t*(C t-(a-t))/((a-t)*(C t-B t))) t ∧
        HasDerivAt C (-(m:ℝ)*C t*(B t-(a-t))/((a-t)*(C t-B t))) t ∧
        (0 < t → (B t)^2 + (C t)^2 + (m:ℝ)*(a-t)^2 < b^2 + c^2 + (m:ℝ)*a^2) := by
  let B := lower m a b c
  let C := upper m a b c
  let D := disc m a b c
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have h0 : B 0 = b ∧ C 0 = c := root_zero m a b c ha (hb.trans hc)
  have hD0 : 0 < D 0 := by
    unfold D
    rw [disc_zero m a b c ha]
    exact sq_pos_of_pos (sub_pos.mpr (hb.trans hc))
  have hDa : ContinuousAt D 0 :=
    (disc_deriv m a b c 0 (by simpa using ha)).continuousAt
  have hBa : ContinuousAt B 0 :=
    (root_derivs m a b c 0 (by simpa using ha) hD0).1.continuousAt
  have hCa : ContinuousAt C 0 :=
    (root_derivs m a b c 0 (by simpa using ha) hD0).2.continuousAt
  have he : ∀ᶠ t in 𝓝 (0:ℝ), 0 < D t ∧ 0 < B t ∧ B t < M ∧ M < C t := by
    have hp : 0 < B 0 := h0.1.symm ▸ (ha.trans_le hab)
    have hl : B 0 < M := h0.1.symm ▸ hb
    have hu : M < C 0 := h0.2.symm ▸ hc
    exact (hDa.eventually (lt_mem_nhds hD0)).and
      ((hBa.eventually (lt_mem_nhds hp)).and
       ((hBa.eventually (gt_mem_nhds hl)).and (hCa.eventually (lt_mem_nhds hu))))
  obtain ⟨δ, hδ, hδa, hbds⟩ := local_interval ha he
  have hpos (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) : 0 < a-t := by linarith [ht.2]
  have hgap (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) : 0 < C t - B t :=
    sub_pos.mpr ((hbds t ht).2.2.1.trans (hbds t ht).2.2.2)
  have hroots (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) :
      HasDerivAt B ((m:ℝ)*B t*(C t-(a-t))/((a-t)*(C t-B t))) t ∧
      HasDerivAt C (-(m:ℝ)*C t*(B t-(a-t))/((a-t)*(C t-B t))) t :=
    root_derivs m a b c t (hpos t ht) (hbds t ht).1
  have hClower (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) : 0 < C t - (a-t) := by
    linarith [(hbds t ht).2.2.2, ht.1]
  have inc : StrictMonoOn B (Icc (0:ℝ) δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hroots t ht).1.continuousAt.continuousWithinAt)
    intro t ht
    have ht' := interior_subset ht
    rw [(hroots t ht').1.deriv]
    exact div_pos (mul_pos (mul_pos hm' (hbds t ht').2.1) (hClower t ht'))
      (mul_pos (hpos t ht') (hgap t ht'))
  have hBlower (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) : a ≤ B t := by
    have hh := inc.monotoneOn (left_mem_Icc.mpr hδ.le) ht ht.1
    rw [h0.1] at hh
    exact hab.trans hh
  let W (t : ℝ) := (B t)^2 + (C t)^2 + (m:ℝ)*(a-t)^2
  have hW (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) :
      HasDerivAt W (-(2*(m:ℝ)*(B t-(a-t))*(C t-(a-t))/(a-t))) t :=
    square_deriv (hpos t ht) (hgap t ht) (hroots t ht).1 (hroots t ht).2
  have dec : StrictAntiOn W (Icc (0:ℝ) δ) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hW t ht).continuousAt.continuousWithinAt)
    intro t ht
    have ht' := interior_subset ht
    rw [(hW t ht').deriv]
    rw [interior_Icc] at ht
    have hlow : 0 < B t - (a-t) := by linarith [hBlower t ht', ht.1]
    exact neg_neg_of_pos (div_pos
      (mul_pos (mul_pos (mul_pos zero_lt_two hm') hlow) (hClower t ht')) (hpos t ht'))
  refine ⟨B, C, δ, hδ, hδa, h0.1, h0.2, ?_⟩
  intro t ht
  obtain ⟨hD, _, hl, hu⟩ := hbds t ht
  obtain ⟨hsum, hprod, _⟩ := root_algebra m a b c t hD
  refine ⟨hBlower t ht, hl, hu, hsum, hprod, (hroots t ht).1, (hroots t ht).2, ?_⟩
  intro ht0
  have hlt := dec (left_mem_Icc.mpr hδ.le) ht ht0
  simpa only [W, h0.1, h0.2, sub_zero] using hlt

#print axioms flow2
#print axioms flow3

end KL
end

/- ======== 08   KLImprove ======== -/

/-!
# The extremal lower vector has a common entry with the target

Combining local moves with compactness avoids any need to construct a
global path or to concatenate its reparametrizations.
-/

noncomputable section
namespace KL
open List Set

variable {x y z w : List ℝ} {a b c M : ℝ} {m : ℕ}

lemma Optimal.perm (ho : Optimal y z) (hp : z ~ x) : Optimal y x := by
  refine ⟨ho.1.perm hp, ho.2.1.perm hp (.refl _), ?_⟩
  intro u hl hu hL hF
  rw [← hp.sum_eq, ← sq_perm hp]
  exact ho.2.2 u (hl.trans hp.length_eq.symm) hu hL (hF.perm hp.symm (.refl _))

/-- A single free coordinate can absorb any available slack. -/
private lemma no_slack_one (ho : Optimal y (c :: w)) (hy : NN y)
    (hM : ∀ u ∈ y, u ≤ M) (h0 : ∀ u ∈ w, u ≤ 0)
    (hs : (c :: w).sum < y.sum) : False := by
  let δ := y.sum - (c :: w).sum
  have hd : 0 < δ := sub_pos.mpr hs
  obtain ⟨hc,hw⟩ := nn_cons.mp ho.1
  have hn : NN ((c+δ) :: w) := nn_cons.mpr ⟨add_nonneg hc hd.le,hw⟩
  have he : ((c+δ) :: w).sum = y.sum := by simp only [δ,sum_cons]; ring
  have hL := barrier hn hy (a := 0) le_rfl hM he.le
    (fun _ ht ht' => False.elim (ht.not_ge ht')) (at_most_one _ (fun u hu _ => h0 u hu))
  have hF : Motion (c :: w) ((c+δ) :: w) := (motion1 hc hd.le).append hw
  have hle := (ho.2.2 _ (by simp) hn hL hF).1
  exact hs.not_ge (he ▸ hle)

/-- If the top level has a positive runner-up, decrease the entire
runner-up block and compensate multiplicatively at the top. -/
private lemma no_slack_many (ho : Optimal y (c :: (replicate m a ++ w))) (hy : NN y)
    (hM : ∀ u ∈ y, u ≤ M) (hw : ∀ u ∈ w, u < a)
    (ha : 0 < a) (hac : a ≤ c) (hm : 0 < m)
    (hs : (c :: (replicate m a ++ w)).sum < y.sum) : False := by
  obtain ⟨C,δ,hδ,hδa,hC,h⟩ := flow2 ha hac hm (sub_pos.mpr hs)
  obtain ⟨d,hd,hdδ,hcut⟩ := threshold_step (fun _ => True) (fun u hu _ => hw u hu) hδ
  have hda := hdδ.trans_lt hδa
  obtain ⟨haC,hprod,_,hgain,hupper⟩ := h d ⟨hd.le,hdδ⟩
  have hw0 : NN w := (nn_append.mp (nn_cons.mp ho.1).2).2
  have hn : NN (C d :: (replicate m (a-d) ++ w)) :=
    nn_cons.mpr ⟨ha.le.trans haC,nn_append.mpr ⟨NN.repl (sub_nonneg.mpr hda.le) _,hw0⟩⟩
  have hsub : (C d :: (replicate m (a-d) ++ w)).sum ≤ y.sum := by
    simp only [sum_cons,sum_append,sum_replicate,nsmul_eq_mul] at hupper ⊢
    linarith only [hupper]
  have hL := barrier hn hy (sub_nonneg.mpr hda.le) hM hsub
    (fun t ht ht' => by
      rw [preserve2 w ht ht' (sub_le_self _ hd.le) hac haC hprod]
      exact ho.2.1 t ht)
    (at_most_one _ (cut_repl (fun u hu _ => hcut u hu trivial) _))
  have hF := (motion3 hm hd hda hC (fun t ht =>
    let ht' : t ∈ Icc (0 : ℝ) δ := ⟨ht.1,ht.2.trans hdδ⟩
    ⟨(h t ht').1,(h t ht').2.2.1⟩)).append hw0
  have hle := (ho.2.2 _ (by simp) hn hL hF).1
  simp only [sum_cons,sum_append,sum_replicate,nsmul_eq_mul] at hle
  linarith only [hle,hgain hd]

/-- The first optimization has eliminated the slack in the total sum. -/
theorem Optimal.sum_eq (ho : Optimal y z) (hy : NN y) (hM : ∀ u ∈ y, u ≤ M)
    (hn : z ≠ []) : z.sum = y.sum := by
  apply le_antisymm (ho.2.1.sum_le ho.1 hy)
  by_contra! hs
  obtain ⟨c,u,hp,hc⟩ := largest hn
  rw [hp.sum_eq] at hs
  by_cases hex : ∃ a ∈ u, 0 < a ∧ True
  · obtain ⟨a,m,w,ha,_,hm,hq,hw⟩ := bunch _ hex
    have hac := hc a (hq.mem_iff.mpr (mem_append_left _ (mem_replicate.mpr ⟨hm.ne',rfl⟩)))
    rw [(hq.cons c).sum_eq] at hs
    exact no_slack_many (ho.perm (hp.trans (hq.cons c))) hy hM
      (fun v hv => hw v hv trivial) ha hac hm hs
  · exact no_slack_one (ho.perm hp) hy hM
      (fun v hv => le_of_not_gt fun hpos => hex ⟨v,hv,hpos,trivial⟩) hs

/-- When b is the only positive coordinate below M, transfer directly
from c to b, keeping c above M. -/
private lemma no_gap_two (ho : Optimal y (b :: c :: w)) (hy : NN y)
    (hM : ∀ u ∈ y, u ≤ M) (hb : b < M) (hc : M < c)
    (hw : ∀ u ∈ w, u < M → u ≤ 0) : False := by
  let d := min (M-b) (c-M) / 2
  have hd : 0 < d := half_pos (lt_min (sub_pos.mpr hb) (sub_pos.mpr hc))
  have hl : b+d < M := by unfold d; linarith [min_le_left (M-b) (c-M)]
  have hu : M < c-d := by unfold d; linarith [min_le_right (M-b) (c-M)]
  obtain ⟨hb0,hr⟩ := nn_cons.mp ho.1
  have hw0 := (nn_cons.mp hr).2
  have hbd := add_nonneg hb0 hd.le
  have hn : NN ((b+d) :: (c-d) :: w) :=
    nn_cons.mpr ⟨hbd, nn_cons.mpr ⟨hbd.trans (hl.trans hu).le,hw0⟩⟩
  have he : ((b+d) :: (c-d) :: w).sum = (b :: c :: w).sum := by simp only [sum_cons]; ring
  have hL := barrier hn hy (a := 0) le_rfl hM (he.le.trans (ho.2.1.sum_le ho.1 hy))
    (fun _ ht ht' => False.elim (ht.not_ge ht'))
    (at_most_one _ (cut_large hu.le hw))
  have hF : Motion (b :: c :: w) ((b+d) :: (c-d) :: w) :=
    (motion2 hb0 hd.le (hl.trans hu).le).append hw0
  have hsq := (ho.2.2 _ (by simp) hn hL hF).2 he
  simp only [sqSum,map_cons,sum_cons] at hsq
  nlinarith only [hsq, mul_pos hd (show 0 < c-b-d by linarith)]

/-- Below b there is a positive block. Move the block and the two
distinguished entries while preserving both total sum and product. -/
private lemma no_gap_many (ho : Optimal y (b :: c :: (replicate m a ++ w))) (hy : NN y)
    (hM : ∀ u ∈ y, u ≤ M) (hb : b < M) (hc : M < c)
    (hw : ∀ u ∈ w, u < M → u < a)
    (ha : 0 < a) (hab : a ≤ b) (hm : 0 < m) : False := by
  obtain ⟨B,C,δ,hδ,hδa,hB,hC,h⟩ := flow3 ha hab hb hc hm
  obtain ⟨d,hd,hdδ,hcut⟩ := threshold_step (fun u => u < M) hw hδ
  have hda := hdδ.trans_lt hδa
  obtain ⟨haB,hBM,hMC,hadd,hprod,_,_,hdec⟩ := h d ⟨hd.le,hdδ⟩
  have hw0 := (nn_append.mp (nn_cons.mp (nn_cons.mp ho.1).2).2).2
  have hn : NN (B d :: C d :: (replicate m (a-d) ++ w)) :=
    nn_cons.mpr ⟨ha.le.trans haB,nn_cons.mpr ⟨(ha.le.trans haB).trans (hBM.trans hMC).le,
      nn_append.mpr ⟨NN.repl (sub_nonneg.mpr hda.le) _,hw0⟩⟩⟩
  have he : (B d :: C d :: (replicate m (a-d) ++ w)).sum =
      (b :: c :: (replicate m a ++ w)).sum := by
    simp only [sum_cons,sum_append,sum_replicate,nsmul_eq_mul]
    linarith only [hadd]
  have hL := barrier hn hy (sub_nonneg.mpr hda.le) hM (he.le.trans (ho.2.1.sum_le ho.1 hy))
    (fun t ht ht' => by
      rw [preserve3 w ht ht' (sub_le_self _ hd.le) hab (hb.trans hc).le haB (hBM.trans hMC).le hprod]
      exact ho.2.1 t ht)
    (at_most_one _ (cut_large hMC.le (cut_repl hcut _)))
  have hF := (motion4 hm hd hda hB hC (fun t ht => by
    obtain ⟨h₁,h₂,h₃,_,_,h₄,h₅,_⟩ := h t ⟨ht.1,ht.2.trans hdδ⟩
    exact ⟨h₁,h₂.trans h₃,h₄,h₅⟩)).append hw0
  have hsq := (ho.2.2 _ (by simp) hn hL hF).2 he
  simp only [sqSum,map_append,map_replicate,map_cons,sum_cons,sum_append,sum_replicate,
    nsmul_eq_mul] at hsq
  linarith only [hsq,hdec hd]

/-- Every extremizer contains the target maximum, with no extra
assumption on its multiplicity or on positivity of the coordinates. -/
theorem Optimal.contains_max (ho : Optimal y z) (hy : NN y) (hlen : z.length = y.length)
    (hM : ∀ u ∈ y, u ≤ M) (hMy : M ∈ y) : M ∈ z := by
  have hn : z ≠ [] := length_pos_iff.mp (by
    rw [hlen]; exact length_pos_iff.mpr (ne_nil_of_mem hMy))
  have hs := ho.sum_eq hy hM hn
  by_contra hmiss
  obtain ⟨b,c,u,hp,hb,hc,hbd⟩ := straddle ho.1 ho.2.1 hs hlen hM hMy hmiss
  by_cases hex : ∃ a ∈ u, 0 < a ∧ a < M
  · obtain ⟨a,m,w,ha,haM,hm,hq,hw⟩ := bunch (fun v => v < M) hex
    have hab := hbd a (hq.mem_iff.mpr (mem_append_left _ (mem_replicate.mpr ⟨hm.ne',rfl⟩))) haM
    exact no_gap_many (ho.perm (hp.trans ((hq.cons c).cons b))) hy hM hb hc hw ha hab hm
  · exact no_gap_two (ho.perm hp) hy hM hb hc
      (fun v hv hvM => le_of_not_gt fun hpos => hex ⟨v,hv,hpos,hvM⟩)

end KL

#print axioms KL.Optimal.contains_max
end

/- ======== 09   KLFactor ======== -/

/-!
# The four elementary directions for the truncated exponential

Here X denotes the generating variable. All derivatives in this file
are with respect to the real parameter in P, coefficient by coefficient.
-/
noncomputable section
namespace KL
open Polynomial

theorem coeff_P (r : ℕ) (x : ℝ) (k : ℕ) :
    (P r x).coeff k = if k ≤ r then x^k / (k.factorial : ℝ) else 0 := by
  simp [P, Nat.lt_succ_iff]

theorem hasDerivAt_P_coeff {r : ℕ} (hr : 1 ≤ r) (x : ℝ) (k : ℕ) :
    HasDerivAt (fun u : ℝ => (P r u).coeff k) ((dP r x).coeff k) x := by
  unfold dP
  cases k with
  | zero =>
    rw [coeff_X_mul_zero]
    simp only [coeff_P, Nat.zero_le, if_true, pow_zero]
    exact hasDerivAt_const _ _
  | succ k =>
    rw [coeff_X_mul, coeff_P]
    simp_rw [coeff_P]
    by_cases hk : k+1 ≤ r
    · simp only [if_pos hk, if_pos (show k ≤ r-1 by omega)]
      convert (hasDerivAt_pow (k+1) x).div_const ((k+1).factorial : ℝ) using 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      have hp : 0 < ((k+1 : ℕ) : ℝ) := by positivity
      field_simp
    · simp only [if_neg hk, if_neg (show ¬ k ≤ r-1 by omega)]
      exact hasDerivAt_const _ _

theorem Pos.add {p q : ℝ[X]} (hp : Pos p) (hq : Pos q) : Pos (p + q) := by
  intro k
  rw [coeff_add]
  exact add_nonneg (hp k) (hq k)

theorem Pos.mul {p q : ℝ[X]} (hp : Pos p) (hq : Pos q) : Pos (p * q) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg fun ij _ => mul_nonneg (hp ij.1) (hq ij.2)

theorem Pos.smul {p : ℝ[X]} (hp : Pos p) {x : ℝ} (hx : 0 ≤ x) : Pos (C x * p) := by
  intro k
  rw [coeff_C_mul]
  exact mul_nonneg hx (hp k)

theorem pos_zero : Pos 0 := by intro k; simp

theorem pos_C {x : ℝ} (hx : 0 ≤ x) : Pos (C x) := by
  intro k
  rw [coeff_C]
  split
  · exact hx
  · exact le_rfl

theorem pos_one : Pos 1 := by simpa using pos_C (show (0 : ℝ) ≤ 1 by exact zero_le_one)

theorem pos_X_pow (k : ℕ) : Pos (X ^ k) := by
  intro n
  rw [coeff_X_pow]
  split <;> simp

theorem P_pos (r : ℕ) {x : ℝ} (hx : 0 ≤ x) : Pos (P r x) := by
  intro k
  rw [coeff_P]
  split <;> positivity

theorem move_I {r : ℕ} (_hr : 1 ≤ r) {x : ℝ} (hx : 0 ≤ x) : Pos (dP r x) := by
  have hX : Pos X := by simpa using pos_X_pow 1
  exact hX.mul (P_pos _ hx)

private theorem dP_eq {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    dP r x = X * P r x - C (x^r) * C ((r.factorial : ℝ)⁻¹) * X^(r+1) := by
  unfold dP P
  rw [Nat.sub_add_cancel hr, Finset.sum_range_succ, div_eq_mul_inv, map_mul]
  ring

private theorem pow_minor {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {i j : ℕ} (hij : i ≤ j) : 0 ≤ a^i * b^j - a^j * b^i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hb := ha.trans hab
  rw [pow_add, pow_add,
    show a^i * (b^i*b^k) - a^i*a^k*b^i = a^i*b^i * (b^k-a^k) by ring]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ ha hab _))

theorem move_II {r : ℕ} (hr : 1 ≤ r) {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) :
    Pos (dP r b * P r c - P r b * dP r c) := by
  have h : Pos (C (c^r) * P r b - C (b^r) * P r c) := by
    intro k
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_P, coeff_P]
    by_cases hk : k ≤ r
    · simp only [if_pos hk]
      rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, mul_comm (c^r)]
      exact div_nonneg (pow_minor hb hbc hk) (by positivity)
    · simp [hk]
  rw [show dP r b * P r c - P r b * dP r c =
      X^(r+1) * (C ((r.factorial : ℝ)⁻¹) * (C (c^r) * P r b - C (b^r) * P r c)) by
    rw [dP_eq hr, dP_eq hr]
    ring]
  exact (pos_X_pow _).mul (h.smul (by positivity))

private theorem coeff_weighted {r : ℕ} (hr : 1 ≤ r) (x : ℝ) (k : ℕ) :
    (C x * dP r x).coeff k = (k : ℝ) * (P r x).coeff k := by
  rw [coeff_C_mul, dP, coeff_P]
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, coeff_P]
    by_cases hk : k+1 ≤ r
    · rw [if_pos hk, if_pos (show k ≤ r-1 by omega), Nat.factorial_succ,
        Nat.cast_mul, pow_succ]
      have hp : 0 < ((k+1 : ℕ) : ℝ) := by positivity
      field_simp
    · rw [if_neg hk, if_neg (show ¬ k ≤ r-1 by omega)]
      simp

/-- The two normalized exponents in a generalized Vandermonde determinant. -/
private theorem secant_pow {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    {m n : ℕ} (hmn : m ≤ n) :
    0 ≤ (c^m-b^m)*a^n + (b^m-a^m)*c^n - (c^m-a^m)*b^n := by
  by_cases hm : m = 0
  · simp [hm]
  rcases hab.eq_or_lt with h | h
  · rw [h]; ring_nf; exact le_rfl
  rcases hbc.eq_or_lt with h' | h'
  · rw [h']; ring_nf; exact le_rfl
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hratio : 1 ≤ (n:ℝ)/m := by
    rw [le_div_iff₀ hm', one_mul]
    exact_mod_cast hmn
  have hs := (convexOn_rpow hratio).secant_mono_aux1
    (show a^m ∈ Set.Ici (0 : ℝ) from pow_nonneg ha _)
    (show c^m ∈ Set.Ici (0 : ℝ) from pow_nonneg hc _)
    (pow_lt_pow_left₀ h ha hm) (pow_lt_pow_left₀ h' hb hm)
  have he (x : ℝ) (hx : 0 ≤ x) : (x^m)^((n:ℝ)/m) = x^n := by
    rw [← Real.rpow_natCast_mul hx, mul_div_cancel₀ _ hm'.ne', Real.rpow_natCast]
  rw [he a ha, he b hb, he c hc] at hs
  exact sub_nonneg.mpr hs

private theorem det_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    0 ≤ a^k*(b^i*c^j-b^j*c^i) + b^k*(c^i*a^j-c^j*a^i) + c^k*(a^i*b^j-a^j*b^i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (hij.trans hjk)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hmn : m ≤ n := by omega
  have hb := ha.trans hab
  have hc := hb.trans hbc
  calc
    0 ≤ a^i*b^i*c^i * ((c^m-b^m)*a^n + (b^m-a^m)*c^n - (c^m-a^m)*b^n) :=
      mul_nonneg (by positivity) (secant_pow ha hab hbc hmn)
    _ = _ := by simp only [pow_add]; ring

/-- Pairing the exponents (i,j) and (j,i) in the two-factor derivative. -/
private def bracket (r : ℕ) (a b : ℝ) (i j : ℕ) : ℝ :=
  (P r a).coeff i * (P r b).coeff j - (P r a).coeff j * (P r b).coeff i

theorem bracket_eq (r : ℕ) (a b : ℝ) {i j : ℕ} (hi : i ≤ r) (hj : j ≤ r) :
    bracket r a b i j = (a^i * b^j - a^j * b^i) / ((i.factorial:ℝ) * j.factorial) := by
  simp only [bracket, coeff_P, if_pos hi, if_pos hj]
  field_simp

private theorem bracket_zero (r : ℕ) (a b : ℝ) {i j : ℕ} (hi : r < j) :
    bracket r a b i j = 0 := by
  simp [bracket, coeff_P, not_le.mpr hi]

private theorem bracket_swap (r : ℕ) (a b : ℝ) (i j : ℕ) :
    bracket r a b i j = -bracket r a b j i := by
  unfold bracket
  ring

theorem signed_nonneg (f : ℕ → ℕ → ℝ)
    (hp : ∀ i j, i ≤ j → 0 ≤ f i j) (hs : ∀ i j, f i j = -f j i) (i j : ℕ) :
    0 ≤ ((j:ℝ)-i) * f i j := by
  rcases le_total i j with h | h
  · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (hp _ _ h)
  · rw [hs i j, mul_neg, ← neg_mul, neg_sub]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (hp _ _ h)

private def skew (r : ℕ) (a b : ℝ) : ℝ[X] :=
  P r a * (C b * dP r b) - (C a * dP r a) * P r b

theorem coeff_skew {r : ℕ} (hr : 1 ≤ r) (a b : ℝ) (k : ℕ) :
    2 * (skew r a b).coeff k =
    ∑ ij ∈ Finset.antidiagonal k, ((ij.2 : ℝ) - ij.1) * bracket r a b ij.1 ij.2 := by
  let f (ij : ℕ × ℕ) := ((ij.2:ℝ)-ij.1) * (P r a).coeff ij.1 * (P r b).coeff ij.2
  have h : (skew r a b).coeff k = ∑ ij ∈ Finset.antidiagonal k, f ij := by
    rw [skew, coeff_sub, coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro ij _
    rw [coeff_weighted hr, coeff_weighted hr]
    unfold f
    ring
  have h' : (skew r a b).coeff k = ∑ ij ∈ Finset.antidiagonal k, f ij.swap :=
    h.trans Finset.Nat.sum_antidiagonal_swap.symm
  rw [two_mul]
  conv_lhs =>
    lhs
    rw [h]
  rw [h', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro ij _
  simp only [f, Prod.fst_swap, Prod.snd_swap, bracket]
  ring

theorem move_III {r : ℕ} (hr : 1 ≤ r) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) :
    Pos (C (-a) * dP r a * P r c + C c * P r a * dP r c) := by
  rw [show C (-a) * dP r a * P r c + C c * P r a * dP r c = skew r a c by
    rw [skew, map_neg]
    ring]
  intro k
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 2 by norm_num)
  rw [coeff_skew hr]
  refine Finset.sum_nonneg ?_
  intro ij _
  apply signed_nonneg _ _ (bracket_swap r a c)
  intro i j hij
  by_cases hj : j ≤ r
  · rw [bracket_eq _ _ _ (hij.trans hj) hj]
    exact div_nonneg (pow_minor ha hac hij) (by positivity)
  · rw [bracket_zero _ _ _ (lt_of_not_ge hj)]

/-- Combining three pairs produces the generalized Vandermonde minor. -/
def triangle (r : ℕ) (a b c : ℝ) (i j : ℕ) : ℝ :=
  a^(r+1)*bracket r b c i j + b^(r+1)*bracket r c a i j + c^(r+1)*bracket r a b i j

theorem triangle_nonneg (r : ℕ) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (i j : ℕ) (hij : i ≤ j) :
    0 ≤ triangle r a b c i j := by
  unfold triangle
  by_cases hj : j ≤ r
  · simp only [bracket_eq r _ _ (hij.trans hj) hj, ← mul_div_assoc, ← add_div]
    exact div_nonneg (det_nonneg ha hab hbc hij (Nat.le_succ_of_le hj)) (by positivity)
  · simp only [bracket_zero r _ _ (lt_of_not_ge hj), mul_zero, add_zero, le_refl]

theorem triangle_swap (r : ℕ) (a b c : ℝ) (i j : ℕ) :
    triangle r a b c i j = -triangle r a b c j i := by
  unfold triangle
  rw [bracket_swap r b c i j, bracket_swap r c a i j, bracket_swap r a b i j]
  ring

def cyclic (r : ℕ) (a b c : ℝ) : ℝ[X] :=
  C (a^(r+1))*skew r b c + C (b^(r+1))*skew r c a + C (c^(r+1))*skew r a b

private theorem cyclic_pos {r : ℕ} (hr : 1 ≤ r) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) : Pos (cyclic r a b c) := by
  intro k
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 2 by norm_num)
  have h : 2 * (cyclic r a b c).coeff k =
      ∑ ij ∈ Finset.antidiagonal k, ((ij.2:ℝ)-ij.1) * triangle r a b c ij.1 ij.2 := by
    simp only [cyclic, coeff_add, coeff_C_mul, mul_add]
    rw [mul_left_comm (2:ℝ) (a^(r+1)), mul_left_comm (2:ℝ) (b^(r+1)),
        mul_left_comm (2:ℝ) (c^(r+1)), coeff_skew hr, coeff_skew hr, coeff_skew hr]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro ij _
    unfold triangle
    ring
  rw [h]
  exact Finset.sum_nonneg fun ij _ =>
    signed_nonneg _ (triangle_nonneg r ha hab hbc) (triangle_swap r a b c) ij.1 ij.2

/-- The boundary terms of the three skew derivatives cancel cyclically. -/
theorem move_IV_eq {r : ℕ} (hr : 1 ≤ r) (a b c : ℝ) :
    C (-a*(c-b)) * dP r a * P r b * P r c +
      C (b*(c-a)) * P r a * dP r b * P r c +
      C (-c*(b-a)) * P r a * P r b * dP r c =
    X^r * (C ((r.factorial : ℝ)⁻¹) * cyclic r a b c) := by
  simp only [cyclic, skew, dP_eq hr, map_neg, map_mul, map_sub, map_pow]
  ring

theorem move_IV {r : ℕ} (hr : 1 ≤ r) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    Pos (C (-a*(c-b)) * dP r a * P r b * P r c +
         C (b*(c-a)) * P r a * dP r b * P r c +
         C (-c*(b-a)) * P r a * P r b * dP r c) := by
  rw [move_IV_eq hr]
  exact (pos_X_pow _).mul ((cyclic_pos hr ha hab hbc).smul (by positivity))

end KL
end

/- ======== 10   KLMoves ======== -/

/-!
# Coefficientwise differentiation and short monotone paths

A derivative of a polynomial-valued function is recorded as a polynomial
whose coefficients are the derivatives. The product rule follows by
differentiating a finite sum along each antidiagonal.
-/

noncomputable section
namespace KL
open Polynomial List Set

variable {a b c δ : ℝ} {m : ℕ} {B C : ℝ → ℝ}

lemma Pos.pow {p : ℝ[X]} (hp : Pos p) (m : ℕ) : Pos (p^m) := by
  induction m with
  | zero => rw [pow_zero]; exact pos_one
  | succ m ih => rw [pow_succ]; exact ih.mul hp

lemma gen_pos (r : ℕ) {x : List ℝ} (hx : NN x) : Pos (gen r x) := by
  induction x with
  | nil => simpa [gen] using pos_one
  | cons a x ih =>
    rw [gen_cons]
    exact (P_pos r (nn_cons.mp hx).1).mul (ih (nn_cons.mp hx).2)

lemma FOrder.append {x y w : List ℝ} (h : FOrder x y) (hw : NN w) :
    FOrder (x ++ w) (y ++ w) := by
  intro r hr k
  have hp : Pos (gen r y - gen r x) := by
    intro i
    rw [coeff_sub]
    exact sub_nonneg.mpr (h r hr i)
  unfold F
  rw [gen_append, gen_append, ← sub_nonneg, ← coeff_sub, ← sub_mul]
  exact hp.mul (gen_pos r hw) k

lemma FOrder.cons {x y : List ℝ} (h : FOrder x y) (ha : 0 ≤ a) :
    FOrder (a :: x) (a :: y) := by
  intro r hr k
  have hp : Pos (gen r y - gen r x) := by
    intro i
    rw [coeff_sub]
    exact sub_nonneg.mpr (h r hr i)
  unfold F
  rw [gen_cons, gen_cons, ← sub_nonneg, ← coeff_sub, ← mul_sub]
  exact (P_pos r ha).mul hp k

/-- A polynomial that records the derivative of every coefficient. -/
def CoeffDeriv (f : ℝ → ℝ[X]) (v : ℝ[X]) (t : ℝ) : Prop :=
  ∀ k : ℕ, HasDerivAt (fun s => (f s).coeff k) (v.coeff k) t

lemma CoeffDeriv.mul {f g : ℝ → ℝ[X]} {v w : ℝ[X]} {t : ℝ}
    (hf : CoeffDeriv f v t) (hg : CoeffDeriv g w t) :
    CoeffDeriv (fun s => f s * g s) (v * g t + f t * w) t := by
  intro k
  simp_rw [coeff_add, coeff_mul, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun ij _ => (hf ij.1).mul (hg ij.2)

lemma CoeffDeriv.pow_succ {f : ℝ → ℝ[X]} {v : ℝ[X]} {t : ℝ}
    (hf : CoeffDeriv f v t) (n : ℕ) :
    CoeffDeriv (fun s => f s ^ (n+1)) (Polynomial.C ((n+1:ℕ):ℝ) * f t ^ n * v) t := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    convert ih.mul hf using 1
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, _root_.pow_succ]
    ring

lemma coeffDeriv_P {r : ℕ} (hr : 1 ≤ r) {f : ℝ → ℝ} {v t : ℝ} (hf : HasDerivAt f v t) :
    CoeffDeriv (fun s => P r (f s)) (Polynomial.C v * dP r (f t)) t := by
  intro k
  rw [coeff_C_mul, mul_comm]
  exact (hasDerivAt_P_coeff hr (f t) k).comp t hf

lemma coeff_mono {f : ℝ → ℝ[X]} (hδ : 0 ≤ δ)
    (h : ∀ t ∈ Icc (0 : ℝ) δ, ∃ v, Pos v ∧ CoeffDeriv f v t) (k : ℕ) :
    (f 0).coeff k ≤ (f δ).coeff k := by
  have hmono : MonotoneOn (fun t => (f t).coeff k) (Icc (0:ℝ) δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      obtain ⟨_,_,hd⟩ := h t ht
      exact (hd k).continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_,_,hd⟩ := h t (interior_subset ht)
      exact (hd k).differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨v,hv,hd⟩ := h t (interior_subset ht)
      rw [(hd k).deriv]
      exact hv k
  exact hmono (left_mem_Icc.mpr hδ) (right_mem_Icc.mpr hδ) hδ

theorem order1 (hc : 0 ≤ c) (hδ : 0 ≤ δ) : FOrder [c] [c+δ] := by
  intro r hr k
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) :
      ∃ v, Pos v ∧ CoeffDeriv (fun s => P r (c+s)) v t := by
    have hd := coeffDeriv_P hr ((hasDerivAt_id' t).const_add c)
    refine ⟨dP r (c+t), move_I hr (add_nonneg hc ht.1), ?_⟩
    simpa using hd
  simpa [F, gen] using coeff_mono hδ h k

theorem order2 (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hc : b+δ ≤ c-δ) :
    FOrder [b,c] [b+δ,c-δ] := by
  intro r hr k
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) :
      ∃ v, Pos v ∧ CoeffDeriv (fun s => P r (b+s) * P r (c-s)) v t := by
    have hd := (coeffDeriv_P hr ((hasDerivAt_id' t).const_add b)).mul
      (coeffDeriv_P hr ((hasDerivAt_id' t).const_sub c))
    refine ⟨_, move_II hr (add_nonneg hb ht.1) (show b+t ≤ c-t by linarith [ht.2]), ?_⟩
    simpa [sub_eq_add_neg] using hd
  simpa [F, gen] using coeff_mono hδ h k

private lemma bundle_III {r n : ℕ} (hr : 1 ≤ r) (ha : 0 < a) (hac : a ≤ c) :
    Pos (Polynomial.C (((n+1:ℕ):ℝ)*c/a) * dP r c * P r a ^ (n+1) +
      P r c * (Polynomial.C ((n+1:ℕ):ℝ) * P r a ^ n * (Polynomial.C (-1) * dP r a))) := by
  let scale := ((n+1:ℕ):ℝ)/a
  have hl : 0 ≤ scale := by unfold scale; positivity
  have he : Polynomial.C (((n+1:ℕ):ℝ)*c/a) = Polynomial.C scale * Polynomial.C c := by
    rw [← map_mul]
    congr 1
    unfold scale
    ring
  have hm : Polynomial.C ((n+1:ℕ):ℝ) = Polynomial.C scale * Polynomial.C a := by
    rw [← map_mul]
    unfold scale
    rw [div_mul_cancel₀ _ ha.ne']
  have hp := (((P_pos r ha.le).pow n).mul (move_III hr ha.le hac)).smul hl
  convert hp using 1
  rw [he, hm, pow_succ]
  simp only [map_neg, map_one]
  ring

private lemma bundle_IV {r n : ℕ} (hr : 1 ≤ r) (ha : 0 < a) (hab : a ≤ b) (hbc : b < c) :
    Pos (Polynomial.C (((n+1:ℕ):ℝ)*b*(c-a)/(a*(c-b))) * dP r b *
          (P r c * P r a ^ (n+1)) +
      P r b * (Polynomial.C (-((n+1:ℕ):ℝ)*c*(b-a)/(a*(c-b))) * dP r c * P r a ^ (n+1) +
            P r c * (Polynomial.C ((n+1:ℕ):ℝ) * P r a ^ n * (Polynomial.C (-1)*dP r a)))) := by
  let scale := ((n+1:ℕ):ℝ)/(a*(c-b))
  have hden := mul_pos ha (sub_pos.mpr hbc)
  have hl : 0 ≤ scale := by unfold scale; exact div_nonneg (by positivity) hden.le
  have he : Polynomial.C (((n+1:ℕ):ℝ)*b*(c-a)/(a*(c-b))) =
      Polynomial.C scale * Polynomial.C (b*(c-a)) := by
    rw [← map_mul]
    congr 1
    unfold scale
    ring
  have hf : Polynomial.C (-((n+1:ℕ):ℝ)*c*(b-a)/(a*(c-b))) =
      Polynomial.C scale * Polynomial.C (-c*(b-a)) := by
    rw [← map_mul]
    congr 1
    unfold scale
    ring
  have hm : Polynomial.C ((n+1:ℕ):ℝ) = Polynomial.C scale * Polynomial.C (a*(c-b)) := by
    rw [← map_mul]
    unfold scale
    rw [div_mul_cancel₀ _ hden.ne']
  have hp := (((P_pos r ha.le).pow n).mul (move_IV hr ha.le hab hbc.le)).smul hl
  convert hp using 1
  rw [he, hf, hm, pow_succ]
  simp only [map_neg, map_one, map_mul, map_sub]
  ring

theorem order3 (hm : 0 < m) (hδ : 0 < δ) (hda : δ < a) (hC : C 0 = c)
    (h : ∀ t ∈ Icc (0:ℝ) δ, a ≤ C t ∧ HasDerivAt C ((m:ℝ)*C t/(a-t)) t) :
    FOrder (c :: replicate m a) (C δ :: replicate m (a-δ)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  intro r hr k
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) :
      ∃ v, Pos v ∧ CoeffDeriv (fun s => P r (C s) * P r (a-s)^(n+1)) v t := by
    obtain ⟨hlt,hd⟩ := h t ht
    have hta : 0 < a-t := sub_pos.mpr (ht.2.trans_lt hda)
    have hac : a-t ≤ C t := (sub_le_self a ht.1).trans hlt
    have hpower := (coeffDeriv_P hr ((hasDerivAt_id' t).const_sub a)).pow_succ n
    exact ⟨_,bundle_III (n := n) hr hta hac,(coeffDeriv_P hr hd).mul hpower⟩
  simpa only [F, gen_cons, gen_repl, hC, sub_zero] using coeff_mono hδ.le hp k

theorem order4 (hm : 0 < m) (hδ : 0 < δ) (hda : δ < a) (hB : B 0 = b) (hC : C 0 = c)
    (h : ∀ t ∈ Icc (0:ℝ) δ, a ≤ B t ∧ B t < C t ∧
        HasDerivAt B ((m:ℝ)*B t*(C t-(a-t))/((a-t)*(C t-B t))) t ∧
        HasDerivAt C (-(m:ℝ)*C t*(B t-(a-t))/((a-t)*(C t-B t))) t) :
    FOrder (b :: c :: replicate m a) (B δ :: C δ :: replicate m (a-δ)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  intro r hr k
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) :
      ∃ v, Pos v ∧ CoeffDeriv (fun s => P r (B s) * (P r (C s) * P r (a-s)^(n+1))) v t := by
    obtain ⟨hlt,hbc,h₁,h₂⟩ := h t ht
    have hta : 0 < a-t := sub_pos.mpr (ht.2.trans_lt hda)
    have hab : a-t ≤ B t := (sub_le_self a ht.1).trans hlt
    have hpower := (coeffDeriv_P hr ((hasDerivAt_id' t).const_sub a)).pow_succ n
    exact ⟨_,bundle_IV (n := n) hr hta hab hbc,
      (coeffDeriv_P hr h₁).mul ((coeffDeriv_P hr h₂).mul hpower)⟩
  simpa only [F, gen_cons, gen_repl, hB, hC, sub_zero] using coeff_mono hδ.le hp k

#print axioms order1
#print axioms order2
#print axioms order3
#print axioms order4

end KL
end

/- ======== 11   KLForward ======== -/

/-!
# The missing direction of the Klemeš order comparison

A compact extremum has a common entry with the target. Cancel it in
the L-tests, invoke induction, then multiply the truncated exponential
back in. Zero padding removes every length restriction.
-/

noncomputable section
namespace KL
open List

theorem motion_of_L {x y : List ℝ} (hx : NN x) (hy : NN y)
    (h : L x y) (hlen : x.length = y.length) : Motion x y := by
  by_cases hnil : y = []
  · subst y
    have hx0 : x = [] := eq_nil_of_length_eq_zero hlen
    rw [hx0]
    exact Motion.refl _
  obtain ⟨M,u,hp,hM⟩ := largest hnil
  have hMy : M ∈ y := hp.mem_iff.mpr mem_cons_self
  have hbd : ∀ v ∈ y, v ≤ M := by
    intro v hv
    rcases mem_cons.mp (hp.mem_iff.mp hv) with rfl|hu
    · exact le_rfl
    exact hM v hu
  obtain ⟨z,hz,hF,ho⟩ := optimal_exists hx hy h
  have hMz := ho.contains_max hy (hz.trans hlen) hbd hMy
  have hq := perm_cons_erase hMz
  have hz' := (nn_cons.mp (ho.1.perm hq)).2
  have hy' := (nn_cons.mp (hy.perm hp)).2
  have hL' := (ho.2.1.perm hq hp).tail
  have hle : (z.erase M).length + 1 = x.length := hq.length_eq.symm.trans hz
  have hle' : u.length + 1 = y.length := hp.length_eq.symm
  have hF' := motion_of_L hz' hy' hL' (by omega)
  exact hF.trans ((hF'.cons (hy M hMy)).perm hq.symm hp.symm)
termination_by x.length
decreasing_by omega

/-- A single global argument, applicable to any symmetric preorder
with closed upper sections, stable under adjoining the same nonnegative
coordinates, and satisfying the four local motion tests. -/
theorem RespectsMoves.of_L {R : List ℝ → List ℝ → Prop} (hR : RespectsMoves R)
    {x y : List ℝ} (hx : NN x) (hy : NN y) (h : L x y) (hlen : x.length = y.length) :
    R x y := motion_of_L hx hy h hlen R hR

lemma continuous_gen_ofFn (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    Continuous (fun v : Fin n → ℝ => (gen r (List.ofFn v)).coeff k) := by
  induction n generalizing k with
  | zero =>
    simp only [List.ofFn_zero]
    exact continuous_const
  | succ n ih =>
    simp_rw [List.ofFn_succ, gen_cons, Polynomial.coeff_mul]
    refine continuous_finset_sum _ (fun ij _ => ?_)
    have hhead : Continuous (fun u => (P r u).coeff ij.1) :=
      continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_P_coeff hr u ij.1).continuousAt)
    have htail : Continuous (fun v : Fin (n+1) → ℝ => fun i : Fin n => v i.succ) :=
      continuous_pi (fun i => continuous_apply i.succ)
    exact (hhead.comp (continuous_apply 0)).mul ((ih ij.2).comp htail)

theorem F_respects_moves : RespectsMoves FOrder where
  refl := FOrder.refl
  trans := FOrder.trans
  perm := FOrder.perm
  append := FOrder.append
  closed := by
    intro x n
    unfold FOrder
    exact closed_forall (fun _r => closed_forall (fun hr => closed_forall
      (fun k => isClosed_le continuous_const (continuous_gen_ofFn n hr k))))
  first := order1
  second := order2
  third := order3
  fourth := order4

theorem forward_equal_length {x y : List ℝ} (hx : NN x) (hy : NN y)
    (h : L x y) (hlen : x.length = y.length) : FOrder x y :=
  F_respects_moves.of_L hx hy h hlen

lemma P_zero (r : ℕ) : P r 0 = 1 := by
  ext k
  rw [coeff_P,Polynomial.coeff_one]
  cases k <;> simp

lemma append_zero_L (x : List ℝ) (m : ℕ) (t : ℝ) (ht : 0 < t) :
    Psi (x ++ replicate m 0) t = Psi x t := by
  simp [psi,ht.le]

lemma append_zero_F (x : List ℝ) (m r k : ℕ) :
    F k r (x ++ replicate m 0) = F k r x := by
  simp [F,P_zero]

/-- The L inequalities imply all coefficient inequalities, simultaneously
in every degree and at every positive truncation order. -/
theorem FOrder_of_L {x y : List ℝ} (hx : NN x) (hy : NN y) (h : L x y) : FOrder x y := by
  have hL : L (x ++ replicate y.length 0) (y ++ replicate x.length 0) := by
    intro t ht
    rw [append_zero_L _ _ _ ht,append_zero_L _ _ _ ht]
    exact h t ht
  have hF := forward_equal_length (nn_append.mpr ⟨hx,NN.repl le_rfl _⟩)
    (nn_append.mpr ⟨hy,NN.repl le_rfl _⟩) hL (by simp [add_comm])
  intro r hr k
  simpa only [append_zero_F] using hF r hr k

end KL
#print axioms KL.RespectsMoves.of_L
#print axioms KL.FOrder_of_L
end

/- ======== 12   KLLimit ======== -/

noncomputable section
namespace KL
open Polynomial Filter Topology Finset

/-!
# Exponential asymptotics of the truncated series

The proof uses a first-moment bound on the omitted tail of the exponential
series. This gives a two-sided estimate valid for every truncation order
without Stirling's formula or an asymptotic estimate of the largest term.
-/

set_option maxHeartbeats 800000

private def exTerm (x : ℝ) (i : ℕ) := x^i / (i.factorial : ℝ)

private def partialExp (x : ℝ) (n : ℕ) := ∑ i ∈ range n, exTerm x i

private lemma exTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    0 ≤ exTerm x i :=
  div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)

private lemma exTerm_next (x : ℝ) (i : ℕ) :
    ((i:ℝ)+1) * exTerm x (i+1) = x * exTerm x i := by
  unfold exTerm
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h : 0 < (i:ℝ)+1 := by positivity
  field_simp

private lemma partial_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ partialExp x n :=
  sum_nonneg fun i _ => exTerm_nonneg hx i

private lemma series_tail (x : ℝ) (n : ℕ) :
    HasSum (fun i => exTerm x (i+n)) (Real.exp x - partialExp x n) := by
  unfold partialExp
  apply (hasSum_nat_add_iff' n).mpr
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ x

private lemma partial_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    partialExp x n ≤ Real.exp x := by
  apply sub_nonneg.mp
  exact hasSum_le (fun i => exTerm_nonneg hx _) hasSum_zero (series_tail x n)

/-- For x ≤ r, the omitted terms cost a factor at most r+1. -/
private lemma exp_le_partial {x : ℝ} {r : ℕ} (hx : 0 ≤ x) (hr : x ≤ (r:ℝ)) :
    Real.exp x ≤ ((r:ℝ)+1) * partialExp x (r+1) := by
  have htail : ((r:ℝ)+1) * (Real.exp x - partialExp x (r+1)) ≤
      x * (Real.exp x - partialExp x r) := by
    refine hasSum_le ?_ ((series_tail x (r+1)).mul_left ((r:ℝ)+1))
      ((series_tail x r).mul_left x)
    intro i
    rw [← Nat.add_assoc, ← exTerm_next x (i+r)]
    apply mul_le_mul_of_nonneg_right _ (exTerm_nonneg hx _)
    rw [Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hle := mul_le_mul_of_nonneg_right hr (Real.exp_pos x).le
  have hp := mul_nonneg hx (partial_nonneg hx r)
  linarith

private lemma exTerm_last {i r : ℕ} (hi : i ≤ r) :
    exTerm (r:ℝ) i ≤ exTerm (r:ℝ) r := by
  suffices aux : ∀ j, i ≤ j → j ≤ r → exTerm (r:ℝ) i ≤ exTerm (r:ℝ) j from
    aux r hi le_rfl
  intro j hij
  induction hij with
  | refl => exact fun _ => le_rfl
  | @step j hij ih =>
    intro hj
    apply (ih (Nat.le_of_succ_le hj)).trans
    apply (mul_le_mul_iff_right₀ (show 0 < (j:ℝ)+1 by positivity)).mp
    rw [exTerm_next]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (exTerm_nonneg (Nat.cast_nonneg _) _)

private lemma exp_le_last (r : ℕ) :
    Real.exp r ≤ ((r:ℝ)+1)^2 * exTerm r r := by
  have h1 : partialExp r (r+1) ≤ ((r:ℝ)+1) * exTerm r r := by
    calc
      _ ≤ ∑ _i ∈ range (r+1), exTerm r r :=
        sum_le_sum (fun _ hi => exTerm_last (Nat.le_of_lt_succ (mem_range.mp hi)))
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ ((r:ℝ)+1) * partialExp r (r+1) := exp_le_partial (Nat.cast_nonneg _) le_rfl
    _ ≤ ((r:ℝ)+1) * (((r:ℝ)+1) * exTerm r r) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

private lemma eval_exp (r : ℕ) (v x : ℝ) :
    (P r v).eval x = partialExp (x*v) (r+1) := by
  unfold P partialExp
  rw [eval_finset_sum]
  apply sum_congr rfl
  intro i _
  simp only [eval_mul, eval_C, eval_pow, eval_X, exTerm, mul_pow]
  ring

private lemma exTerm_mul (x v : ℝ) (i : ℕ) :
    exTerm (x*v) i = v^i * exTerm x i := by
  unfold exTerm
  rw [mul_pow]
  ring

theorem eval_P_pos (r : ℕ) {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) :
    0 < (P r v).eval x := by
  rw [eval_exp]
  have h : exTerm (x*v) 0 ≤ partialExp (x*v) (r+1) :=
    single_le_sum (f := exTerm (x*v))
      (fun i _ => exTerm_nonneg (mul_nonneg hx hv) i) (mem_range.mpr (Nat.succ_pos _))
  exact lt_of_lt_of_le (by simp [exTerm]) h

/-- A uniform estimate, including the joining point v = 1 and v = 0. -/
theorem exp_P_bounds (r : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    Real.exp ((r:ℝ) * psi 1 v) ≤ ((r:ℝ)+1)^2 * (P r v).eval (r:ℝ) ∧
    (P r v).eval (r:ℝ) ≤ Real.exp ((r:ℝ) * psi 1 v) := by
  rw [eval_exp]
  have hr : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
  have hx := mul_nonneg hr hv
  rcases le_or_gt v 1 with h | h
  · rw [psi, if_pos h]
    have hle := exp_le_partial hx (mul_le_of_le_one_right hr h)
    refine ⟨hle.trans ?_, partial_le_exp hx _⟩
    apply mul_le_mul_of_nonneg_right _ (partial_nonneg hx _)
    nlinarith [sq_nonneg (r:ℝ)]
  · have he : Real.exp ((r:ℝ) * psi 1 v) = v^r * Real.exp (r:ℝ) := by
      rw [psi, if_neg (not_le.mpr h), div_one, one_mul, mul_add, mul_one, Real.exp_add,
        Real.exp_nat_mul (Real.log v) r, Real.exp_log (zero_lt_one.trans h), mul_comm]
    rw [he]
    constructor
    · have hl : exTerm ((r:ℝ)*v) r ≤ partialExp ((r:ℝ)*v) (r+1) :=
        single_le_sum (f := exTerm ((r:ℝ)*v))
          (fun i _ => exTerm_nonneg hx i) (mem_range.mpr (Nat.lt_succ_self _))
      calc
        _ ≤ v^r * (((r:ℝ)+1)^2 * exTerm r r) :=
          mul_le_mul_of_nonneg_left (exp_le_last r) (pow_nonneg hv r)
        _ = ((r:ℝ)+1)^2 * exTerm ((r:ℝ)*v) r := by rw [exTerm_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hl (sq_nonneg _)
    · apply le_trans _ (mul_le_mul_of_nonneg_left (partial_le_exp hr (r+1)) (pow_nonneg hv r))
      unfold partialExp
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro i hi
      rw [exTerm_mul]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ h.le (Nat.le_of_lt_succ (mem_range.mp hi))) (exTerm_nonneg hr i)

theorem log_P_bounds (r : ℕ) (hr : 0 < r) {v : ℝ} (hv : 0 ≤ v) :
    psi 1 v - 2 * (Real.log ((r:ℝ)+1) / (r:ℝ)) ≤
        Real.log ((P r v).eval (r:ℝ)) / (r:ℝ) ∧
    Real.log ((P r v).eval (r:ℝ)) / (r:ℝ) ≤ psi 1 v := by
  have hpos : 0 < (r:ℝ) := by exact_mod_cast hr
  have hp := eval_P_pos r hv hpos.le
  obtain ⟨hl, hu⟩ := exp_P_bounds r hv
  have hlo := Real.log_le_log (Real.exp_pos _) hl
  have hup := Real.log_le_log hp hu
  rw [Real.log_exp, Real.log_mul (by positivity) hp.ne', Real.log_pow,
      Nat.cast_ofNat] at hlo
  rw [Real.log_exp] at hup
  constructor
  · apply (le_div_iff₀ hpos).mpr
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hpos.ne']
    linarith
  · exact (div_le_iff₀ hpos).mpr (by rwa [mul_comm])

private lemma log_nat_ratio :
    Tendsto (fun r : ℕ => Real.log ((r:ℝ)+1) / (r:ℝ)) atTop (𝓝 0) := by
  have hr : Tendsto (fun r : ℕ => (r:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun r : ℕ => Real.log (r:ℝ) / (r:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hr
  have h2 := Real.tendsto_log_nat_add_one_sub_log.div_atTop hr
  simpa only [← add_div, sub_add_cancel, add_zero] using h2.add h1

/-- The limiting kernel in the direction from F-order to L-order. -/
theorem limit_P {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun r : ℕ => Real.log ((P r v).eval (r:ℝ)) / (r:ℝ)) atTop (𝓝 (psi 1 v)) := by
  have hlow : Tendsto (fun r : ℕ => psi 1 v - 2 * (Real.log ((r:ℝ)+1) / (r:ℝ)))
      atTop (𝓝 (psi 1 v)) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := psi 1 v)).sub (log_nat_ratio.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · exact (eventually_gt_atTop 0).mono fun r hr => (log_P_bounds r hr hv).1
  · exact (eventually_gt_atTop 0).mono fun r hr => (log_P_bounds r hr hv).2

#print axioms exp_P_bounds
#print axioms limit_P

end KL
end

/- ======== 13   KLReverse ======== -/

/-!
# From coefficient inequalities to the kernel inequalities

Evaluate the generating polynomials at r/t. The normalized logarithm
converges to the sum of Klemeš kernels, one factor at a time.
-/

noncomputable section
namespace KL
open Polynomial Filter Topology

private lemma eval_mono_coeff {p q : ℝ[X]} {s : ℝ} (hs : 0 ≤ s)
    (hpq : ∀ k, p.coeff k ≤ q.coeff k) : p.eval s ≤ q.eval s := by
  let n := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < n := Nat.lt_succ_of_le (le_max_left _ _)
  have hq : q.natDegree < n := Nat.lt_succ_of_le (le_max_right _ _)
  rw [eval_eq_sum_range' hp, eval_eq_sum_range' hq]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hpq i) (pow_nonneg hs i))

lemma eval_P_scaled (r : ℕ) (t u : ℝ) :
    (P r u).eval ((r : ℝ) / t) = (P r (u / t)).eval (r : ℝ) := by
  simp only [P, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, div_pow]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [div_eq_mul_inv]
  ring

lemma eval_gen_pos {x : List ℝ} (hx : NN x) (r : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 < (gen r x).eval s := by
  induction x with
  | nil => simp [gen]
  | cons u x ih =>
    obtain ⟨hu, hx⟩ := nn_cons.mp hx
    rw [gen_cons, eval_mul]
    exact mul_pos (eval_P_pos r hu hs) (ih hx)

lemma scaled_psi {t : ℝ} (ht : 0 < t) (u : ℝ) :
    t * psi 1 (u / t) = psi t u := by
  by_cases hu : u ≤ t
  · have h : u / t ≤ 1 := (div_le_one ht).mpr hu
    rw [psi, if_pos h, psi, if_pos hu, mul_div_cancel₀ _ ht.ne']
  · have h : ¬ u / t ≤ 1 := fun h' => hu ((div_le_one ht).mp h')
    rw [psi, if_neg h, psi, if_neg hu, div_one, one_mul]

def normalizedLog (x : List ℝ) (t : ℝ) (r : ℕ) :=
  t * (Real.log ((gen r x).eval ((r : ℝ) / t)) / (r : ℝ))

lemma normalizedLog_tendsto {x : List ℝ} (hx : NN x) {t : ℝ} (ht : 0 < t) :
    Tendsto (normalizedLog x t) atTop (𝓝 (Psi x t)) := by
  induction x with
  | nil =>
    unfold normalizedLog
    simp [gen, Psi]
  | cons u x ih =>
    obtain ⟨hu, hx⟩ := nn_cons.mp hx
    rw [psi_cons, ← scaled_psi ht]
    refine (((limit_P (div_nonneg hu ht.le)).const_mul t).add (ih hx)).congr'
      (Eventually.of_forall ?_)
    intro r
    have hs : 0 ≤ (r : ℝ) / t := div_nonneg (Nat.cast_nonneg _) ht.le
    simp only [normalizedLog, gen_cons, eval_mul]
    rw [Real.log_mul (eval_P_pos r hu hs).ne' (eval_gen_pos hx r hs).ne',
        eval_P_scaled, add_div, mul_add]

theorem L_of_FOrder {x y : List ℝ} (hx : NN x) (hy : NN y) (h : FOrder x y) : L x y := by
  intro t ht
  apply le_of_tendsto_of_tendsto (normalizedLog_tendsto hx ht) (normalizedLog_tendsto hy ht)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
  have hs : 0 ≤ (r : ℝ) / t := div_nonneg (Nat.cast_nonneg _) ht.le
  have he : (gen r x).eval ((r : ℝ) / t) ≤ (gen r y).eval ((r : ℝ) / t) :=
    eval_mono_coeff hs (h r hr)
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Real.log_le_log (eval_gen_pos hx r hs) he)
      (Nat.cast_nonneg _)) ht.le

end KL

#print axioms KL.L_of_FOrder
end

/- ======== 14   KLTheorem ======== -/

/-!
# Equivalence of the Klemeš orders

Ivo Klemeš, Symmetric polynomials, p-norm inequalities, and certain
functionals related to majorization (2008), arXiv:0806.2686,
equations (4), (12), (13), and the proposed converse of Theorem 9.

The last theorem is written without any project-specific definitions.
In Mathlib, log 0 = 0, so the positive part of log at 0 is exactly 0.
-/

noncomputable section
namespace KL
open Polynomial List

theorem L_iff_FOrder {x y : List ℝ} (hx : NN x) (hy : NN y) : L x y ↔ FOrder x y :=
  ⟨FOrder_of_L hx hy, L_of_FOrder hx hy⟩

lemma F_zero (x : List ℝ) (r : ℕ) : F 0 r x = 1 := by
  unfold F
  induction x with
  | nil => simp [gen]
  | cons a x ih =>
    rw [gen_cons, mul_coeff_zero, coeff_P, ih]
    simp

lemma psi_formula {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    psi t u = min u t + t * max (Real.log (u/t)) 0 := by
  rcases le_or_gt u t with h|h
  · have hl := Real.log_nonpos (div_nonneg hu ht.le) ((div_le_one ht).mpr h)
    rw [psi, if_pos h, min_eq_left h, max_eq_right hl, mul_zero, add_zero]
  · have hl := Real.log_pos ((one_lt_div ht).mpr h)
    rw [psi, if_neg h.not_ge, min_eq_right h.le, max_eq_left hl.le]
    ring

lemma nn_vector {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) : NN (ofFn x) := by
  intro u hu
  obtain ⟨i,rfl⟩ := mem_ofFn.mp hu
  exact hx i

lemma psi_vector {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 < t) :
    Psi (ofFn x) t = ∑ i, (min (x i) t + t * max (Real.log (x i/t)) 0) := by
  rw [Psi, map_ofFn, sum_ofFn]
  exact Finset.sum_congr rfl (fun i _ => psi_formula (hx i) ht)

lemma F_vector {n : ℕ} (x : Fin n → ℝ) (k r : ℕ) :
    F k r (ofFn x) =
    (∏ i, ∑ j ∈ Finset.range (r+1), C ((x i)^j/(j.factorial:ℝ)) * X^j).coeff k := by
  rw [F,gen,map_ofFn,prod_ofFn]
  rfl

/-- Direct comparison of (4) with (12)-(13), in every dimension.
There is no assumption on sorting, strict positivity, or the two sums. -/
theorem klemes_equivalence {n : ℕ} (x y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (∀ t : ℝ, 0 < t →
       (∑ i, (min (x i) t + t * max (Real.log (x i/t)) 0)) ≤
       (∑ i, (min (y i) t + t * max (Real.log (y i/t)) 0))) ↔
    (∀ k r : ℕ, 1 ≤ k → 1 ≤ r →
       (∏ i, ∑ j ∈ Finset.range (r+1), C ((x i)^j/(j.factorial:ℝ)) * X^j).coeff k ≤
       (∏ i, ∑ j ∈ Finset.range (r+1), C ((y i)^j/(j.factorial:ℝ)) * X^j).coeff k) := by
  constructor
  · intro h k r _ hr
    rw [← F_vector, ← F_vector]
    refine FOrder_of_L (nn_vector hx) (nn_vector hy) (fun t ht => ?_) r hr k
    rw [psi_vector hx ht,psi_vector hy ht]
    exact h t ht
  · intro h t ht
    rw [← psi_vector hx ht,← psi_vector hy ht]
    refine L_of_FOrder (nn_vector hx) (nn_vector hy) (fun r hr k => ?_) t ht
    cases k with
    | zero => rw [F_zero,F_zero]
    | succ k =>
      rw [F_vector,F_vector]
      exact h (k+1) r (Nat.succ_pos _) hr

end KL

#check KL.klemes_equivalence
#print axioms KL.L_iff_FOrder
#print axioms KL.klemes_equivalence
end

/- ======== 15   KLGeneration ======== -/

/-!
# The least compatible relation

The order generated by the four motions under the stated closedness,
permutation, concatenation and transitivity rules is precisely the
L-order on nonnegative vectors of equal length.
-/

noncomputable section
namespace KL
open List Set

theorem L_respects_moves : RespectsMoves L where
  refl := fun _ _ _ => le_rfl
  trans := fun h g t ht => (h t ht).trans (g t ht)
  perm := L.perm
  append := by
    intro x y w h _ t ht
    rw [psi_append,psi_append]
    exact add_le_add (h t ht) le_rfl
  closed := by
    intro x n
    unfold L
    exact closed_forall (fun _t => closed_forall (fun ht =>
      isClosed_le continuous_const (continuous_sum_map_ofFn n (continuous_psi ht))))
  first := by
    intro c δ hc hδ
    exact L_of_FOrder (by simp [hc]) (by simp [add_nonneg hc hδ]) (order1 hc hδ)
  second := by
    intro b c δ hb hδ hc
    have hb' := add_nonneg hb hδ
    have hc' := hb'.trans hc
    exact L_of_FOrder (by simp [hb,show 0 ≤ c by linarith]) (by simp [hb',hc']) (order2 hb hδ hc)
  third := by
    intro a c δ m C hm hd hda hC h
    have ha := hd.trans hda
    have hc := (ha.trans_le (h 0 (left_mem_Icc.mpr hd.le)).1).le.trans_eq hC
    have hc' := (ha.trans_le (h δ (right_mem_Icc.mpr hd.le)).1).le
    exact L_of_FOrder (nn_cons.mpr ⟨hc,NN.repl ha.le _⟩)
      (nn_cons.mpr ⟨hc',NN.repl (sub_nonneg.mpr hda.le) _⟩) (order3 hm hd hda hC h)
  fourth := by
    intro a b c δ m B C hm hd hda hB hC h
    have ha := hd.trans hda
    obtain ⟨hb,hc,_⟩ := h 0 (left_mem_Icc.mpr hd.le)
    obtain ⟨hb',hc',_⟩ := h δ (right_mem_Icc.mpr hd.le)
    rw [hB,hC] at hc
    rw [hB] at hb
    exact L_of_FOrder (nn_cons.mpr ⟨ha.le.trans hb,nn_cons.mpr
        ⟨(ha.le.trans hb).trans hc.le,NN.repl ha.le _⟩⟩)
      (nn_cons.mpr ⟨ha.le.trans hb',nn_cons.mpr
        ⟨(ha.le.trans hb').trans hc'.le,NN.repl (sub_nonneg.mpr hda.le) _⟩⟩)
      (order4 hm hd hda hB hC h)

theorem generated_order {x y : List ℝ} (hx : NN x) (hy : NN y) (hlen : x.length = y.length) :
    L x y ↔ ∀ R : List ℝ → List ℝ → Prop, RespectsMoves R → R x y :=
  ⟨fun h => motion_of_L hx hy h hlen,fun h => h L L_respects_moves⟩

end KL
#print axioms KL.generated_order
end

/- ======== 16   KLInfBasic ======== -/

/-!
# Nonnegative infinite sequences

A comparison with a supremum is expressed by quantifying over its real
upper bounds. This includes the unbounded case and uses no convention
for a divergent real series.
-/

noncomputable section
namespace KL
open List

def pref (y : ℕ → ℝ) (n : ℕ) : List ℝ := (range n).map y

def InfNN (y : ℕ → ℝ) : Prop := ∀ i, 0 ≤ y i

def InfL (x y : ℕ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ z : ℝ, (∀ m, Psi (pref y m) t ≤ z) → ∀ n, Psi (pref x n) t ≤ z

def InfF (x y : ℕ → ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ k : ℕ, ∀ z : ℝ, (∀ m, F k r (pref y m) ≤ z) → ∀ n, F k r (pref x n) ≤ z

@[simp] lemma pref_zero (y : ℕ → ℝ) : pref y 0 = [] := rfl

lemma pref_succ (y : ℕ → ℝ) (n : ℕ) : pref y (n+1) = pref y n ++ [y n] := by
  simp [pref,range_succ]

lemma nn_pref {y : ℕ → ℝ} (hy : InfNN y) (n : ℕ) : NN (pref y n) := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_map.mp hu
  exact hy _

end KL
end

/- ======== 17   KLInfReverse ======== -/

/-!
# Infinite sequences, from the coefficients to the kernels

For a fixed degree cutoff, the nonnegative linear combination of the
coefficients with weights s^k is approximated from below by one prefix.
This uses only monotonicity of the prefix coefficients. No interchange
between infinite series, logarithms and suprema is required.
-/

noncomputable section
namespace KL
open Polynomial Filter Topology

lemma F_pref_mono {y : ℕ → ℝ} (hy : InfNN y) (k r : ℕ) :
    Monotone (fun n => F k r (pref y n)) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have hP : Pos (P r (y n) - 1) := by
    intro i
    rw [coeff_sub, coeff_one]
    split
    · subst i
      simp [coeff_P]
    · simpa only [sub_zero] using P_pos r (hy n) i
  have h := ((gen_pos r (nn_pref hy n)).mul hP) k
  rw [mul_sub, mul_one, coeff_sub, sub_nonneg] at h
  simp only [F, pref_succ, gen_append, gen_cons, show gen r [] = 1 by simp [gen], mul_one]
  exact h

/-- An upper bound on the sums over a directed family of prefixes passes
to any finite sum of coordinatewise lower bounds on their suprema. -/
private lemma sum_upper_bound (p : ℕ → ℝ) (q : ℕ → ℕ → ℝ)
    (hm : ∀ i, Monotone (fun m => q m i))
    (h : ∀ i z, (∀ m, q m i ≤ z) → p i ≤ z)
    (N : ℕ) (z : ℝ) (hz : ∀ m, ∑ i ∈ Finset.range N, q m i ≤ z) :
    ∑ i ∈ Finset.range N, p i ≤ z := by
  induction N generalizing z with
  | zero => simpa using hz 0
  | succ N ih =>
    simp only [Finset.sum_range_succ] at hz ⊢
    refine le_sub_iff_add_le.mp (ih _ fun m => le_sub_iff_add_le.mpr ?_)
    refine le_sub_iff_add_le'.mp (h N _ fun l => le_sub_iff_add_le'.mpr ?_)
    exact (add_le_add
      (Finset.sum_le_sum (fun i _ => hm i (le_max_left m l)))
      (hm N (le_max_right m l))).trans (hz (max m l))

private lemma eval_pref_bound {x y : ℕ → ℝ} (hy : InfNN y) (h : InfF x y)
    (n : ℕ) {r : ℕ} (hr : 1 ≤ r) {s : ℝ} (hs : 0 < s)
    {z : ℝ} (hz : ∀ m, (gen r (pref y m)).eval s ≤ z) :
    (gen r (pref x n)).eval s ≤ z := by
  let N := (gen r (pref x n)).natDegree + 1
  rw [eval_eq_sum_range' (show (gen r (pref x n)).natDegree < N from Nat.lt_succ_self _)]
  refine sum_upper_bound _ (fun m i => F i r (pref y m) * s^i) ?_ ?_ N _ ?_
  · exact fun i _ _ hml => mul_le_mul_of_nonneg_right (F_pref_mono hy i r hml) (pow_nonneg hs.le i)
  · intro i a ha
    refine (le_div_iff₀ (pow_pos hs i)).mp (h r hr i _ ?_ n)
    exact fun m => (le_div_iff₀ (pow_pos hs i)).mpr (ha m)
  · intro m
    let M := max N ((gen r (pref y m)).natDegree + 1)
    have hM : (gen r (pref y m)).natDegree < M :=
      Nat.lt_succ_self _ |>.trans_le (le_max_right _ _)
    refine le_trans ?_ (hz m)
    rw [eval_eq_sum_range' hM]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
      (fun i _ _ => mul_nonneg (gen_pos r (nn_pref hy m) i) (pow_nonneg hs.le i))

lemma normalizedLog_le {x : List ℝ} (hx : NN x) {t : ℝ} (ht : 0 < t)
    {r : ℕ} (hr : 1 ≤ r) : normalizedLog x t r ≤ Psi x t := by
  induction x with
  | nil => simp [normalizedLog, gen, Psi]
  | cons u x ih =>
    obtain ⟨hu, hx⟩ := nn_cons.mp hx
    have hs : 0 ≤ (r : ℝ) / t := div_nonneg (Nat.cast_nonneg _) ht.le
    rw [psi_cons, ← scaled_psi ht, normalizedLog, gen_cons, eval_mul,
      Real.log_mul (eval_P_pos r hu hs).ne' (eval_gen_pos hx r hs).ne', eval_P_scaled,
      add_div, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (log_P_bounds r hr (div_nonneg hu ht.le)).2 ht.le)
      (ih hx)

private lemma normalizedLog_le_iff {x : List ℝ} (hx : NN x) {t : ℝ} (ht : 0 < t)
    {r : ℕ} (hr : 1 ≤ r) (z : ℝ) :
    normalizedLog x t r ≤ z ↔ (gen r x).eval ((r:ℝ)/t) ≤ Real.exp (z / t * r) := by
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [normalizedLog, mul_comm t, ← le_div_iff₀ ht, div_le_iff₀ hr',
    Real.log_le_iff_le_exp (eval_gen_pos hx r (div_nonneg hr'.le ht.le))]

theorem InfL_of_InfF {x y : ℕ → ℝ} (hx : InfNN x) (hy : InfNN y) (h : InfF x y) :
    InfL x y := by
  intro t ht z hz n
  refine le_of_tendsto (normalizedLog_tendsto (nn_pref hx n) ht) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
  apply (normalizedLog_le_iff (nn_pref hx n) ht hr z).mpr
  refine eval_pref_bound hy h n hr (div_pos (Nat.cast_pos.mpr hr) ht) (fun m => ?_)
  exact (normalizedLog_le_iff (nn_pref hy m) ht hr z).mp
    ((normalizedLog_le (nn_pref hy m) ht hr).trans (hz m))

end KL

#print axioms KL.InfL_of_InfF
end

/- ======== 18   KLSeparation ======== -/

/-!
# Failure of a kernel inequality gives exponential separation

At the scale r/t the generating functions separate even after a
fixed polynomial loss. This lemma is uniform over all upper vectors
with the same upper bound on the failed kernel test.
-/

noncomputable section
namespace KL
open List Real Filter Topology Polynomial

variable {x y : List ℝ} {t z : ℝ}

lemma Psi_nonneg (hx : NN x) (ht : 0 < t) : 0 ≤ Psi x t := by
  induction x with
  | nil => simp [Psi]
  | cons u x ih =>
    obtain ⟨hu,hx⟩ := nn_cons.mp hx
    rw [psi_cons,psi_formula hu ht]
    exact add_nonneg (add_nonneg (le_min hu ht.le) (mul_nonneg ht.le (le_max_right _ _))) (ih hx)

lemma psi_mono_time (u : ℝ) {s : ℝ} (hs : 0 < s) (hst : s ≤ t) : psi s u ≤ psi t u := by
  rcases le_or_gt u t with h|h
  · rw [show psi t u = u by simp [psi,h]]
    exact psi_le hs
  · have ht := hs.trans_le hst
    rw [psi_log hs (hst.trans h.le), psi_log ht h.le]
    have hq := log_le_sub_one_of_pos (div_pos ht hs)
    rw [Real.log_div ht.ne' hs.ne'] at hq
    have hm := mul_le_mul_of_nonneg_left hq hs.le
    rw [mul_sub s (t/s), mul_div_cancel₀ _ hs.ne'] at hm
    linarith only [hm, mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr (Real.log_le_log ht h.le))]

lemma Psi_mono_time (y : List ℝ) {s : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    Psi y s ≤ Psi y t := List.sum_le_sum (fun u _ => psi_mono_time u hs hst)

lemma coefficient_term_le_eval (hx : NN x) (r k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    F k r x * s^k ≤ (gen r x).eval s := by
  let N := max k (gen r x).natDegree + 1
  have hN : (gen r x).natDegree < N := Nat.lt_succ_of_le (le_max_right _ _)
  have hk : k < N := Nat.lt_succ_of_le (le_max_left _ _)
  rw [eval_eq_sum_range' hN]
  exact Finset.single_le_sum (f := fun i => (gen r x).coeff i * s^i)
    (fun i _ => mul_nonneg (gen_pos r hx i) (pow_nonneg hs i)) (Finset.mem_range.mpr hk)

private lemma log_cost_limit (x : List ℝ) (t : ℝ) (m : ℕ) (B : ℝ) (hx : NN x) (ht : 0 < t) :
    Tendsto (fun r : ℕ => normalizedLog x t r -
      t * ((m:ℝ) * (log ((r:ℝ)+1) / (r:ℝ)) + log B / (r:ℝ)))
      atTop (𝓝 (Psi x t)) := by
  have hr : Tendsto (fun r : ℕ => (r:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hfrac : Tendsto (fun r : ℕ => log ((r:ℝ)+1) / (r:ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℕ => log (r:ℝ) / (r:ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hr
    have h2 := Real.tendsto_log_nat_add_one_sub_log.div_atTop hr
    simpa only [← add_div,sub_add_cancel,add_zero] using h2.add h1
  have hB := (tendsto_const_nhds (x := Real.log B)).div_atTop hr
  simpa using (normalizedLog_tendsto hx ht).sub (((hfrac.const_mul (m:ℝ)).add hB).const_mul t)

lemma separation_cross (hx : NN x) (ht : 0 < t) (hgap : z < Psi x t)
    (m : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∃ R : ℕ, ∀ r : ℕ, R ≤ r → 1 ≤ r →
      ∀ q : ℕ, 1 ≤ q → ∀ y : List ℝ, NN y → (q:ℝ) * Psi y t ≤ (r:ℝ) * z →
        ((r:ℝ)+1)^m * B * (exp (c*r) * (gen q y).eval ((q:ℝ)/t)) <
          (gen r x).eval ((r:ℝ)/t) := by
  let c := (Psi x t-z)/2/t
  have hc : 0 < c := div_pos (half_pos (sub_pos.mpr hgap)) ht
  have hcut : z+t*c < Psi x t := by
    unfold c
    rw [mul_div_cancel₀ _ ht.ne']
    linarith
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((log_cost_limit x t m B hx ht).eventually
    (lt_mem_nhds hcut))
  refine ⟨c,hc,R,?_⟩
  intro r hr hr' q hq y hy hyt
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr'
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have h₁ := (mul_le_mul_of_nonneg_left (normalizedLog_le hy ht hq) hq'.le).trans hyt
  rw [normalizedLog, mul_left_comm (q:ℝ) t, mul_div_cancel₀ _ hq'.ne'] at h₁
  have h₂ : z + t*c < normalizedLog x t r -
      t * ((m:ℝ) * (log ((r:ℝ)+1) / (r:ℝ)) + log B / (r:ℝ)) := hR r hr
  have hyy := eval_gen_pos hy q (div_nonneg hq'.le ht.le)
  have hxx := eval_gen_pos hx r (div_nonneg hp.le ht.le)
  rw [← Real.log_lt_log_iff (by positivity) hxx, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hB.ne', Real.log_mul (exp_pos _).ne' hyy.ne',
    Real.log_exp,Real.log_pow]
  unfold normalizedLog at h₂
  field_simp at h₂
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [h₁,h₂]

lemma eval_separation (hx : NN x) (ht : 0 < t) (hgap : z < Psi x t)
    (m : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∃ R : ℕ, ∀ r : ℕ, R ≤ r → 1 ≤ r →
      ∀ y : List ℝ, NN y → Psi y t ≤ z →
        ((r:ℝ)+1)^m * B * (exp (c*r) * (gen r y).eval ((r:ℝ)/t)) <
          (gen r x).eval ((r:ℝ)/t) := by
  obtain ⟨c,hc,R,h⟩ := separation_cross hx ht hgap m hB
  exact ⟨c,hc,R,fun r hr hp y hy hyt => h r hr hp r hp y hy
    (mul_le_mul_of_nonneg_left hyt (Nat.cast_nonneg r))⟩

end KL

#print axioms KL.separation_cross
#print axioms KL.eval_separation
end

/- ======== 19   KLInterval ======== -/

/-!
# Order intervals have no gaps

At a fixed t, use the additive continuous coordinate sum + Psi(t).
It bounds the sum from above on the nonnegative cone, so all witnesses
at one specified height belong to a fixed compact set.
-/

noncomputable section
namespace KL
namespace Segment
open Set List

def level (t : ℝ) (x : List ℝ) := x.sum + Psi x t

def hits (t r : ℝ) (x y : List ℝ) : Prop :=
  ∃ z : List ℝ, NN z ∧ z.length = x.length ∧ L x z ∧ L z y ∧ level t z = r

def spans (t : ℝ) (x y : List ℝ) : Prop :=
  NN x → NN y ∧ y.length = x.length ∧ L x y ∧
    ∀ r : ℝ, level t x < r → level t y ≤ r ∨ hits t r x y

variable {x y z w : List ℝ} {t r : ℝ}

lemma level_perm (hp : x ~ y) : level t x = level t y := by
  rw [level,level,hp.sum_eq,psi_perm hp]

lemma level_append (x y : List ℝ) (t : ℝ) :
    level t (x++y) = level t x + level t y := by
  simp only [level,sum_append,psi_append]
  ring

lemma spans_refl (x : List ℝ) : spans t x x :=
  fun hx => ⟨hx,rfl,L_respects_moves.refl x,fun _ h => .inl h.le⟩

lemma spans_trans (h : spans t x y) (g : spans t y z) : spans t x z := by
  intro hx
  obtain ⟨hy,hyx,hxy,hu⟩ := h hx
  obtain ⟨hz,hzy,hyz,hv⟩ := g hy
  refine ⟨hz,hzy.trans hyx,L_respects_moves.trans hxy hyz,fun r hr => ?_⟩
  rcases hu r hr with hle|⟨w,hw,hwl,hxw,hwy,he⟩
  · rcases hle.eq_or_lt with he|hlt
    · exact .inr ⟨y,hy,hyx,hxy,hyz,he⟩
    rcases hv r hlt with hle|⟨w,hw,hwl,hyw,hwz,he⟩
    · exact .inl hle
    exact .inr ⟨w,hw,hwl.trans hyx,L_respects_moves.trans hxy hyw,hwz,he⟩
  exact .inr ⟨w,hw,hwl,hxw,L_respects_moves.trans hwy hyz,he⟩

lemma spans_perm (h : spans t x y) (p : x ~ z) (q : y ~ w) : spans t z w := by
  intro hz
  obtain ⟨hy,hyx,hxy,hu⟩ := h (hz.perm p.symm)
  refine ⟨hy.perm q,q.length_eq.symm.trans (hyx.trans p.length_eq),
    hxy.perm p q,fun r hr => ?_⟩
  rw [← level_perm p] at hr
  rcases hu r hr with hle|⟨u,hu,hul,hxu,huy,he⟩
  · exact .inl ((level_perm q).ge.trans hle)
  exact .inr ⟨u,hu,hul.trans p.length_eq,hxu.perm p (.refl _),huy.perm (.refl _) q,he⟩

lemma spans_append (h : spans t x y) (hw : NN w) : spans t (x++w) (y++w) := by
  intro hxw
  obtain ⟨hy,hyx,hxy,hu⟩ := h (nn_append.mp hxw).1
  refine ⟨nn_append.mpr ⟨hy,hw⟩,by simp [hyx],L_respects_moves.append hxy hw,fun r hr => ?_⟩
  rw [level_append] at hr
  rcases hu (r-level t w) (lt_sub_iff_add_lt.mpr hr) with hle|⟨u,hu,hul,hxu,huy,he⟩
  · rw [level_append]
    exact .inl (le_sub_iff_add_le.mp hle)
  exact .inr ⟨u++w,nn_append.mpr ⟨hu,hw⟩,by simp [hul],
    L_respects_moves.append hxu hw,L_respects_moves.append huy hw,
    by rw [level_append,he,sub_add_cancel]⟩

lemma level_cont (ht : 0 < t) (n : ℕ) :
    Continuous (fun v : Fin n → ℝ => level t (ofFn v)) := by
  have hs : Continuous (fun v : Fin n → ℝ => (ofFn v).sum) := by
    simp_rw [List.sum_ofFn]
    exact continuous_finset_sum _ (fun i _ => continuous_apply i)
  exact hs.add (continuous_sum_map_ofFn n (continuous_psi ht))

lemma nn_closed (n : ℕ) : IsClosed {v : Fin n → ℝ | NN (ofFn v)} := by
  have he : {v : Fin n → ℝ | NN (ofFn v)} = {v | ∀ i, 0 ≤ v i} := by
    ext v
    simp [NN,List.mem_ofFn]
  rw [he]
  exact closed_forall (fun i => isClosed_le continuous_const (continuous_apply i))

lemma L_closed_on {A : Type} [TopologicalSpace A] {n m : ℕ} {p : A → Fin n → ℝ} {q : A → Fin m → ℝ}
    (hp : Continuous p) (hq : Continuous q) : IsClosed {v | L (ofFn (p v)) (ofFn (q v))} := by
  unfold L
  exact closed_forall (fun _t => closed_forall (fun ht =>
    isClosed_le ((continuous_sum_map_ofFn n (continuous_psi ht)).comp hp)
      ((continuous_sum_map_ofFn m (continuous_psi ht)).comp hq)))

lemma hits_closed (ht : 0 < t) (x : List ℝ) (n : ℕ) (r : ℝ) :
    IsClosed {v : Fin n → ℝ | hits t r x (ofFn v)} := by
  let K := Icc (0 : Fin x.length → ℝ) (fun _ => r)
  have hi : IsCompact K := isCompact_Icc
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hi
  let A := (Fin n → ℝ) × K
  let p : A → Fin x.length → ℝ := fun v => v.2.val
  have hpc : Continuous p := continuous_subtype_val.comp continuous_snd
  let T : Set A := {v | L x (ofFn (p v)) ∧ L (ofFn (p v)) (ofFn v.1) ∧ level t (ofFn (p v)) = r}
  have hT : IsClosed T := by
    unfold T
    rw [Set.setOf_and,Set.setOf_and]
    exact ((L_respects_moves.closed x _).preimage hpc).inter
      ((L_closed_on hpc continuous_fst).inter
        (isClosed_eq ((level_cont ht _).comp hpc) continuous_const))
  have he : {v : Fin n → ℝ | hits t r x (ofFn v)} = Prod.fst '' T := by
    ext v
    constructor
    · rintro ⟨z,hz,hzl,hxz,hzy,hzr⟩
      obtain ⟨u,rfl⟩ : ∃ u : Fin x.length → ℝ, ofFn u = z := by
        rw [← hzl]
        exact ⟨z.get,ofFn_get _⟩
      have hm (i : Fin x.length) : u i ∈ ofFn u := mem_ofFn.mpr ⟨i,rfl⟩
      have hmax : (ofFn u).sum ≤ r := by
        rw [← hzr]
        exact le_add_of_nonneg_right (Psi_nonneg hz ht)
      have hu : u ∈ K := ⟨fun i => hz _ (hm i),
        fun i => (List.single_le_sum hz _ (hm i)).trans hmax⟩
      exact ⟨(v,⟨u,hu⟩),⟨hxz,hzy,hzr⟩,rfl⟩
    · rintro ⟨⟨v,u⟩,⟨hxz,hzy,hzr⟩,rfl⟩
      exact ⟨ofFn u.val,nn_vector (fun i => u.property.1 i),length_ofFn,hxz,hzy,hzr⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hT

lemma spans_closed (ht : 0 < t) (x : List ℝ) (n : ℕ) :
    IsClosed {v : Fin n → ℝ | spans t x (ofFn v)} := by
  unfold spans
  apply closed_forall
  intro _
  rw [Set.setOf_and,Set.setOf_and,Set.setOf_and]
  have hlen : IsClosed {v : Fin n → ℝ | (ofFn v).length = x.length} := by
    simp only [length_ofFn]
    exact isClosed_eq continuous_const continuous_const
  refine (nn_closed n).inter (hlen.inter ((L_respects_moves.closed x n).inter ?_))
  apply closed_forall
  intro r
  apply closed_forall
  intro _
  rw [Set.setOf_or]
  exact (isClosed_le (level_cont ht n) continuous_const).union (hits_closed ht x n r)

end Segment
end KL
#print axioms KL.Segment.spans_closed
end

/- ======== 20   KLBetween ======== -/

/-! # Strict interpolation in the logarithmic order -/

noncomputable section
namespace KL
open Set List
namespace Segment

variable {t a b c d δ s u : ℝ} {m : ℕ} {B C : ℝ → ℝ} {x y : List ℝ}

lemma segment (p : ℝ → List ℝ) (hd : 0 ≤ d)
    (h0 : p 0 = x) (h1 : p d = y)
    (hp : ∀ s ∈ Icc (0:ℝ) d, NN (p s) ∧ (p s).length = x.length)
    (hl : ∀ s u : ℝ, 0 ≤ s → s ≤ u → u ≤ d → L (p s) (p u))
    (hc : ContinuousOn (fun s => level t (p s)) (Icc 0 d)) :
    spans t x y := by
  intro _
  obtain ⟨hy,hyx⟩ := hp d (right_mem_Icc.mpr hd)
  have he := hl 0 d le_rfl hd le_rfl
  rw [h1] at hy hyx
  rw [h0,h1] at he
  refine ⟨hy,hyx,he,fun r hr => ?_⟩
  rcases le_or_gt (level t y) r with hle|hgt
  · exact .inl hle
  obtain ⟨s,hs,hsr⟩ := intermediate_value_Icc hd hc (show r ∈ Icc (level t (p 0)) (level t (p d))
    from by rw [h0,h1]; exact ⟨hr.le,hgt.le⟩)
  have hsx := hl 0 s le_rfl hs.1 hs.2
  have hsy := hl s d hs.1 hs.2 le_rfl
  rw [h0] at hsx
  rw [h1] at hsy
  exact .inr ⟨p s,(hp s hs).1,(hp s hs).2,hsx,hsy,hsr⟩

lemma level_cons {p : ℝ → List ℝ} {f : ℝ → ℝ} {S : Set ℝ} (ht : 0 < t)
    (hf : ContinuousOn f S) (hp : ContinuousOn (fun s => level t (p s)) S) :
    ContinuousOn (fun s => level t (f s :: p s)) S := by
  have hc := (hf.add ((continuous_psi ht).comp_continuousOn hf)).add hp
  apply hc.congr
  intro s _
  simp only [level,sum_cons,psi_cons,Function.comp_apply]
  ring

lemma level_single {f : ℝ → ℝ} {S : Set ℝ} (ht : 0 < t) (hf : ContinuousOn f S) :
    ContinuousOn (fun s => level t [f s]) S :=
  level_cons (p := fun _ => []) ht hf continuousOn_const

lemma level_replicate (ht : 0 < t) (a : ℝ) (m : ℕ) (S : Set ℝ) :
    ContinuousOn (fun s => level t (replicate m (a-s))) S := by
  induction m with
  | zero =>
    simp only [replicate_zero]
    exact continuousOn_const
  | succ m ih =>
    simp only [replicate_succ]
    exact level_cons ht (continuousOn_const.sub continuousOn_id) ih

lemma spans_first (ht : 0 < t) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    spans t [c] [c+d] := by
  apply segment (fun s => [c+s]) hd (by simp) rfl
  · intro s hs
    simp [add_nonneg hc hs.1]
  · intro s u hs hsu _
    simpa only [add_sub_cancel,add_sub_assoc,add_sub_cancel_left,
      show c+s+(u-s) = c+u by ring] using L_respects_moves.first (add_nonneg hc hs) (sub_nonneg.mpr hsu)
  exact level_single ht (continuousOn_const.add continuousOn_id)

lemma spans_second (ht : 0 < t) (hb : 0 ≤ b) (hd : 0 ≤ d) (hbc : b+d ≤ c-d) :
    spans t [b,c] [b+d,c-d] := by
  apply segment (fun s => [b+s,c-s]) hd (by simp) rfl
  · intro s hs
    simp [add_nonneg hb hs.1, show 0 ≤ c-s by linarith [hs.2]]
  · intro s u hs hsu hud
    have h := L_respects_moves.second (c := c-s) (add_nonneg hb hs) (sub_nonneg.mpr hsu)
      (by linarith)
    rw [show b+s+(u-s) = b+u by ring,show c-s-(u-s) = c-u by ring] at h
    exact h
  exact level_cons ht (continuousOn_const.add continuousOn_id)
    (level_single ht (continuousOn_const.sub continuousOn_id))

lemma spans_third (ht : 0 < t) (hm : 0 < m) (hd : 0 < d) (hda : d < a) (hC : C 0 = c)
    (h : ∀ v ∈ Icc (0:ℝ) d, a ≤ C v ∧ HasDerivAt C ((m:ℝ)*C v/(a-v)) v) :
    spans t (c :: replicate m a) (C d :: replicate m (a-d)) := by
  apply segment (fun v => C v :: replicate m (a-v)) hd.le (by simp [hC]) rfl
  · intro s hs
    exact ⟨nn_cons.mpr ⟨(hd.trans hda).le.trans (h s hs).1,
      NN.repl (sub_nonneg.mpr (hs.2.trans hda.le)) _⟩,by simp⟩
  · intro s u hs hsu hud
    rcases hsu.eq_or_lt with rfl|hsu
    · exact L_respects_moves.refl _
    have h1 := L_respects_moves.third (a := a-s) (C := fun v => C (s+v)) hm
      (sub_pos.mpr hsu) (by linarith) (congrArg C (add_zero s)) (fun v hv => by
        obtain ⟨hv0,hv1⟩ := hv
        obtain ⟨hC1,hC2⟩ := h (s+v) ⟨by linarith,by linarith⟩
        refine ⟨by linarith,?_⟩
        rw [show a-s-v = a-(s+v) by ring]
        simpa only [mul_one,Function.comp_def] using hC2.comp v ((hasDerivAt_id' v).const_add s))
    simpa only [add_sub_cancel,show a-s-(u-s) = a-u by ring] using h1
  exact level_cons ht (fun v hv => (h v hv).2.continuousAt.continuousWithinAt)
    (level_replicate ht a m _)

lemma spans_fourth (ht : 0 < t) (hm : 0 < m) (hd : 0 < d) (hda : d < a)
    (hB : B 0 = b) (hC : C 0 = c)
    (h : ∀ v ∈ Icc (0:ℝ) d, a ≤ B v ∧ B v < C v ∧
      HasDerivAt B ((m:ℝ)*B v*(C v-(a-v))/((a-v)*(C v-B v))) v ∧
      HasDerivAt C (-(m:ℝ)*C v*(B v-(a-v))/((a-v)*(C v-B v))) v) :
    spans t (b :: c :: replicate m a) (B d :: C d :: replicate m (a-d)) := by
  apply segment (fun v => B v :: C v :: replicate m (a-v)) hd.le (by simp [hB,hC]) rfl
  · intro s hs
    obtain ⟨hb,hbc,_⟩ := h s hs
    have hb0 := (hd.trans hda).le.trans hb
    exact ⟨nn_cons.mpr ⟨hb0,nn_cons.mpr ⟨hb0.trans hbc.le,
      NN.repl (sub_nonneg.mpr (hs.2.trans hda.le)) _⟩⟩,by simp⟩
  · intro s u hs hsu hud
    rcases hsu.eq_or_lt with rfl|hsu
    · exact L_respects_moves.refl _
    have h1 := L_respects_moves.fourth (a := a-s) (B := fun v => B (s+v)) (C := fun v => C (s+v))
      hm (sub_pos.mpr hsu) (by linarith) (congrArg B (add_zero s)) (congrArg C (add_zero s))
      (fun v hv => by
        obtain ⟨hv0,hv1⟩ := hv
        obtain ⟨hB1,hBC,hB2,hC2⟩ := h (s+v) ⟨by linarith,by linarith⟩
        refine ⟨by linarith,hBC,?_⟩
        rw [show a-s-v = a-(s+v) by ring]
        have ha' := (hasDerivAt_id' v).const_add s
        simpa only [mul_one,Function.comp_def] using And.intro (hB2.comp v ha') (hC2.comp v ha'))
    simpa only [add_sub_cancel,show a-s-(u-s) = a-u by ring] using h1
  exact level_cons ht (fun v hv => (h v hv).2.2.1.continuousAt.continuousWithinAt)
    (level_cons ht (fun v hv => (h v hv).2.2.2.continuousAt.continuousWithinAt)
      (level_replicate ht a m _))

theorem spans_respects (ht : 0 < t) : RespectsMoves (spans t) where
  refl := spans_refl
  trans := spans_trans
  perm := spans_perm
  append := spans_append
  closed := spans_closed ht
  first := spans_first ht
  second := spans_second ht
  third := spans_third ht
  fourth := spans_fourth ht

end Segment
open Segment

theorem L_between {x y : List ℝ} (hx : NN x) (hy : NN y) (hlen : x.length = y.length)
    (hle : L x y) (hne : ¬ L y x) :
    ∃ z : List ℝ, NN z ∧ z.length = x.length ∧ L x z ∧ L z y ∧ ¬ L z x ∧ ¬ L y z := by
  unfold L at hne
  push_neg at hne
  obtain ⟨t,ht,hlt⟩ := hne
  have hl : level t x < level t y := add_lt_add_of_le_of_lt (hle.sum_le hx hy) hlt
  obtain ⟨r,hxr,hry⟩ := exists_between hl
  have h := (spans_respects ht).of_L hx hy hle hlen hx
  obtain ⟨z,hz,hzl,hxz,hzy,he⟩ := (h.2.2.2 r hxr).resolve_left hry.not_ge
  refine ⟨z,hz,hzl,hxz,hzy,?_,?_⟩
  · intro hzx
    have hf : level t z ≤ level t x := add_le_add (hzx.sum_le hz hx) (hzx t ht)
    exact hxr.not_ge (he ▸ hf)
  · intro hyz
    have hf : level t y ≤ level t z := add_le_add (hyz.sum_le hy hz) (hyz t ht)
    exact hry.not_ge (he ▸ hf)

end KL
#print axioms KL.L_between
end

/- ======== 21   KLRank ======== -/

/-!
# A continuous strict rank on the decreasing nonnegative cone

The rank is the first truncation evaluated at 1. Equality in its monotonicity
forces equality of every coefficient in the first truncation. Its negative
roots recover the positive entries with their multiplicities.
-/

noncomputable section
namespace KL
open List Polynomial

private lemma eval_first (a z : ℝ) : (P 1 a).eval z = 1 + a * z := by
  simp [P, Finset.sum_range_succ]

private lemma gen_first_pos {x : List ℝ} {a : ℝ} (ha : 0 < a)
    (hx : ∀ u ∈ x, u < a) : 0 < (gen 1 x).eval (-(1/a)) := by
  induction x with
  | nil => simp [gen]
  | cons b x ih =>
    rw [gen_cons,eval_mul,eval_first]
    apply mul_pos _ (ih (fun u hu => hx u (mem_cons_of_mem b hu)))
    have h := (div_lt_one ha).mpr (hx b (by simp))
    rw [mul_neg,← mul_div_assoc,mul_one]
    linarith

private lemma first_head_le {x y : List ℝ} {a b : ℝ} (hb : 0 ≤ b)
    (hy : ∀ u ∈ y, b ≥ u) (hg : gen 1 (a :: x) = gen 1 (b :: y)) : a ≤ b := by
  by_contra! h
  have ha := hb.trans_lt h
  have hp := gen_first_pos (x := b :: y) ha (by
    intro u hu
    rcases mem_cons.mp hu with rfl|hu
    · exact h
    · exact (hy u hu).trans_lt h)
  have he : (gen 1 (a :: x)).eval (-(1/a)) = 0 := by
    rw [gen_cons,eval_mul,eval_first,mul_neg,← mul_div_assoc,mul_one,
      div_self ha.ne',add_neg_cancel,zero_mul]
  exact hp.ne' (hg ▸ he)

lemma first_injective_sorted {x y : List ℝ} (hx : NN x) (hy : NN y)
    (hs : x.Pairwise (· ≥ ·)) (ht : y.Pairwise (· ≥ ·))
    (hn : x.length = y.length) (hg : gen 1 x = gen 1 y) : x = y := by
  induction x generalizing y with
  | nil => simpa using hn.symm
  | cons a x ih =>
    cases y with
    | nil => simp at hn
    | cons b y =>
      obtain ⟨ha,hxt⟩ := nn_cons.mp hx
      obtain ⟨hb,hyt⟩ := nn_cons.mp hy
      obtain ⟨has,hst⟩ := pairwise_cons.mp hs
      obtain ⟨hbs,htt⟩ := pairwise_cons.mp ht
      have he := le_antisymm (first_head_le hb hbs hg) (first_head_le ha has hg.symm)
      subst b
      have hp : P 1 a ≠ 0 := by
        intro h
        have hz := eval_first a 0
        simp [h] at hz
      rw [gen_cons,gen_cons] at hg
      exact congrArg (a :: ·) (ih hxt hyt hst htt (Nat.succ.inj hn) (mul_left_cancel₀ hp hg))

private lemma eval_one_lt_of_ne {p q : ℝ[X]} (hle : ∀ k, p.coeff k ≤ q.coeff k)
    (hne : p ≠ q) : p.eval 1 < q.eval 1 := by
  let n := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < n := Nat.lt_succ_of_le (le_max_left _ _)
  have hq : q.natDegree < n := Nat.lt_succ_of_le (le_max_right _ _)
  rw [eval_eq_sum_range' hp,eval_eq_sum_range' hq]
  simp only [one_pow,mul_one]
  have hh : ∀ i ∈ Finset.range n, p.coeff i ≤ q.coeff i := fun i _ => hle i
  apply lt_of_le_of_ne (Finset.sum_le_sum hh)
  intro h
  apply hne
  ext i
  by_cases hi : i < n
  · exact (Finset.sum_eq_sum_iff_of_le hh).mp h i (Finset.mem_range.mpr hi)
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_le (not_lt.mp hi)),
        coeff_eq_zero_of_natDegree_lt (hq.trans_le (not_lt.mp hi))]

def firstRank {n : ℕ} (x : Fin n → ℝ) := ∏ i, (1+x i)

lemma continuous_firstRank (n : ℕ) : Continuous (firstRank (n := n)) :=
  continuous_finset_prod _ (fun i _ => continuous_const.add (continuous_apply i))

lemma firstRank_eq {n : ℕ} (x : Fin n → ℝ) :
    firstRank x = (gen 1 (ofFn x)).eval 1 := by
  simp [firstRank,gen,map_ofFn,prod_ofFn,eval_prod,eval_first,Function.comp_def]

lemma firstRank_lt {n : ℕ} {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : Antitone x) (ht : Antitone y) (hle : L (ofFn x) (ofFn y)) (hne : x ≠ y) :
    firstRank x < firstRank y := by
  rw [firstRank_eq,firstRank_eq]
  apply eval_one_lt_of_ne (FOrder_of_L (nn_vector hx) (nn_vector hy) hle 1 le_rfl)
  intro hg
  apply hne
  apply ofFn_injective
  exact first_injective_sorted (nn_vector hx) (nn_vector hy)
    (pairwise_ofFn.mpr (fun _ _ h => hs h.le))
    (pairwise_ofFn.mpr (fun _ _ h => ht h.le)) (by simp) hg

lemma sorted_vector {n : ℕ} (x : List ℝ) (hn : x.length = n) :
    ∃ y : Fin n → ℝ, x ~ ofFn y ∧ Antitone y := by
  let w := x.mergeSort (fun a b => decide (a ≥ b))
  have hw : w ~ x := mergeSort_perm _ _
  have hs : w.Pairwise (· ≥ ·) := sorted_mergeSort' (· ≥ ·) x
  have hlen : w.length = n := hw.length_eq.trans hn
  obtain ⟨y,hy⟩ : ∃ y : Fin n → ℝ, ofFn y = w := by
    rw [← hlen]
    exact ⟨w.get,ofFn_get _⟩
  refine ⟨y,by rw [hy]; exact hw.symm,?_⟩
  have hp : (ofFn y).Pairwise (· ≥ ·) := hy.symm ▸ hs
  intro i j hij
  rcases hij.eq_or_lt with rfl|h
  · exact le_rfl
  exact pairwise_ofFn.mp hp h

end KL

#print axioms KL.firstRank_lt
#print axioms KL.sorted_vector
end

/- ======== 22   KLChain ======== -/

/-!
# Continuous monotone paths in compact intervals with a strict rank

A maximal chain is compact because each comparability section is closed.
Its rank image is an interval by order density. A continuous injection
from a compact space into the real line is a homeomorphism onto its image.
-/

noncomputable section
namespace KL
open Set

variable {α : Type*} [TopologicalSpace α] [T2Space α]

private theorem compact_chain {K : Set α} (hK : IsCompact K)
    (r : α → α → Prop) (hr : ∀ a, r a a)
    (hc : ∀ b, IsClosed {a | r a b ∨ r b a}) :
    ∃ C : Set α, C ⊆ K ∧ IsCompact C ∧
      (∀ a ∈ C, ∀ b ∈ C, r a b ∨ r b a) ∧
      ∀ a ∈ K, (∀ b ∈ C, r a b ∨ r b a) → a ∈ C := by
  classical
  let S : Set (Set α) := {C | C ⊆ K ∧ ∀ a ∈ C, ∀ b ∈ C, r a b ∨ r b a}
  have hub : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ B ∈ S, ∀ s ∈ c, s ⊆ B := by
    intro c hs ht
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s h => subset_sUnion_of_mem h⟩
    · intro a ha
      obtain ⟨s,hs',ha⟩ := mem_sUnion.mp ha
      exact (hs hs').1 ha
    · intro a ha b hb
      obtain ⟨s,hs',ha⟩ := mem_sUnion.mp ha
      obtain ⟨t,ht',hb⟩ := mem_sUnion.mp hb
      obtain ⟨w,hw,hsw,htw⟩ := ht.directedOn s hs' t ht'
      exact (hs hw).2 a (hsw ha) b (htw hb)
  obtain ⟨C,hC⟩ := zorn_subset S hub
  obtain ⟨hsub,hord⟩ := hC.1
  have hfull : ∀ a ∈ K, (∀ b ∈ C, r a b ∨ r b a) → a ∈ C := by
    intro a ha hb
    have hins : insert a C ∈ S := by
      refine ⟨insert_subset ha hsub, ?_⟩
      intro b hbi d hdi
      rcases mem_insert_iff.mp hbi with hba | hb' <;>
        rcases mem_insert_iff.mp hdi with hda | hd
      · subst b d
        exact Or.inl (hr _)
      · subst b
        exact hb _ hd
      · subst d
        exact (hb _ hb').symm
      · exact hord _ hb' _ hd
    exact hC.2 hins (subset_insert _ _) (mem_insert _ _)
  refine ⟨C,hsub,hK.of_isClosed_subset ?_ hsub,hord,hfull⟩
  apply isClosed_of_closure_subset
  intro a ha
  apply hfull a (closure_minimal hsub hK.isClosed ha)
  intro b hb
  exact closure_minimal (fun z hz => hord z hz b hb) (hc b) ha

/-- On a compact ordered interval, closed comparability sections, a
continuous strict rank and strict interpolation give a continuous path.
The path is defined on the whole real line and is constant outside [0,1]. -/
theorem compact_rank_path {K : Set α} (hK : IsCompact K)
    (r : α → α → Prop) (hr : ∀ a, r a a)
    (ht : ∀ {a b c}, r a b → r b c → r a c)
    (hc : ∀ b, IsClosed {a | r a b ∨ r b a})
    (ρ : α → ℝ) (hρ : Continuous ρ)
    (hstrict : ∀ a ∈ K, ∀ b ∈ K, r a b → a ≠ b → ρ a < ρ b)
    (hbetween : ∀ a ∈ K, ∀ b ∈ K, r a b → a ≠ b →
      ∃ c ∈ K, r a c ∧ r c b ∧ a ≠ c ∧ c ≠ b)
    {x y : α} (hx : x ∈ K) (hy : y ∈ K) (hends : ∀ a ∈ K, r x a ∧ r a y) :
    ∃ γ : ℝ → α, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      (∀ t, γ t ∈ K) ∧ (∀ s t, s ≤ t → r (γ s) (γ t)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ρ (γ t) = ρ x + (ρ y - ρ x) * t := by
  classical
  obtain ⟨C,hsub,hcomp,hord,hfull⟩ := compact_chain hK r hr hc
  have hx' := hfull x hx (fun a ha => Or.inl (hends a (hsub ha)).1)
  have hy' := hfull y hy (fun a ha => Or.inr (hends a (hsub ha)).2)
  have hle : ∀ {a b}, a ∈ C → b ∈ C → ρ a ≤ ρ b → r a b := by
    intro a b ha hb hab
    rcases hord a ha b hb with h | h
    · exact h
    by_cases he : b = a
    · subst b
      exact hr a
    exact False.elim (hab.not_gt (hstrict b (hsub hb) a (hsub ha) h he))
  have heq : ∀ {a b}, a ∈ C → b ∈ C → ρ a = ρ b → a = b := by
    intro a b ha hb hab
    by_contra hne
    exact hab.not_lt (hstrict a (hsub ha) b (hsub hb) (hle ha hb hab.le) hne)
  have hrange : ∀ q : ℝ, ρ x ≤ q → q ≤ ρ y → ∃ z : C, ρ z = q := by
    intro q hxq hqy
    have hlow : IsCompact (C ∩ {a | ρ a ≤ q}) :=
      hcomp.inter_right (isClosed_le hρ continuous_const)
    have hupp : IsCompact (C ∩ {a | q ≤ ρ a}) :=
      hcomp.inter_right (isClosed_le continuous_const hρ)
    obtain ⟨a,⟨ha,haq⟩,hmax⟩ := hlow.exists_isMaxOn ⟨x,hx',hxq⟩ hρ.continuousOn
    obtain ⟨b,⟨hb,hqb⟩,hmin⟩ := hupp.exists_isMinOn ⟨y,hy',hqy⟩ hρ.continuousOn
    change ρ a ≤ q at haq
    change q ≤ ρ b at hqb
    rcases haq.eq_or_lt with he | haq
    · exact ⟨⟨a,ha⟩,he⟩
    rcases hqb.eq_or_lt with he | hqb
    · exact ⟨⟨b,hb⟩, he.symm⟩
    have hab : ρ a < ρ b := haq.trans hqb
    have hne : a ≠ b := fun h => hab.ne (congrArg ρ h)
    obtain ⟨c,hc',hac,hcb,hac',hcb'⟩ :=
      hbetween a (hsub ha) b (hsub hb) (hle ha hb hab.le) hne
    have hcC : c ∈ C := by
      apply hfull c hc'
      intro d hd
      rcases le_total (ρ d) q with h | h
      · exact Or.inr (ht (hle hd ha (hmax ⟨hd,h⟩)) hac)
      · exact Or.inl (ht hcb (hle hb hd (hmin ⟨hd,h⟩)))
    rcases le_total (ρ c) q with h | h
    · exact False.elim ((hstrict a (hsub ha) c hc' hac hac').not_ge (hmax ⟨hcC,h⟩))
    · exact False.elim ((hstrict c hc' b (hsub hb) hcb hcb').not_ge (hmin ⟨hcC,h⟩))
  have hxy : ρ x ≤ ρ y := by
    by_cases he : x = y
    · exact le_of_eq (congrArg ρ he)
    exact (hstrict x hx y hy (hends x hx).2 he).le
  let q : ℝ → ℝ := fun t => max (ρ x) (min (ρ y) (ρ x + (ρ y - ρ x) * t))
  have hq : Continuous q :=
    continuous_const.max
      (continuous_const.min (continuous_const.add (continuous_const.mul continuous_id')))
  have hmq : Monotone q := by
    intro s t hst
    exact max_le_max le_rfl (min_le_min le_rfl
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hst (sub_nonneg.mpr hxy))))
  have hex (t : ℝ) : ∃ z : C, ρ z = q t :=
    hrange _ (le_max_left _ _) (max_le hxy (min_le_left _ _))
  choose g hg using hex
  haveI : CompactSpace C := isCompact_iff_compactSpace.mp hcomp
  let f : C → ℝ := fun a => ρ a
  have hf : Continuous f := hρ.comp continuous_subtype_val
  have hfi : Function.Injective f := fun a b h => Subtype.ext (heq a.property b.property h)
  have hgcont : Continuous g := by
    rw [(hf.isClosedEmbedding hfi).isEmbedding.continuous_iff]
    have hfg : f ∘ g = q := funext hg
    exact hfg.symm ▸ hq
  refine ⟨fun t => (g t).val, continuous_subtype_val.comp hgcont, ?_, ?_,
    fun t => hsub (g t).property, ?_, ?_⟩
  · exact heq (g 0).property hx' ((hg 0).trans (by simp [q,min_eq_right hxy]))
  · exact heq (g 1).property hy' ((hg 1).trans (by simp [q,max_eq_right hxy]))
  · intro s t hst
    apply hle (g s).property (g t).property
    rw [hg s,hg t]
    exact hmq hst
  · intro t ht'
    have h₀ := mul_nonneg (sub_nonneg.mpr hxy) ht'.1
    have h₁ := mul_le_of_le_one_right (sub_nonneg.mpr hxy) ht'.2
    rw [hg t]
    exact (max_eq_right (le_min hxy (le_add_of_nonneg_right h₀))).trans
      (min_eq_right (by linarith))

end KL

#print axioms KL.compact_rank_path
end

/- ======== 23   KLPath ======== -/

/-!
# Continuous monotone paths for the Klemeš order

On the decreasing nonnegative cone every order interval admits a continuous
monotone path between its endpoints. The first rank is affine in time on
[0,1]. This statement concerns continuity, without a differentiability claim.
-/

noncomputable section
namespace KL
open List Set

variable {n : ℕ} {x y : Fin n → ℝ}

def pathInterval (x y : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | (∀ i, 0 ≤ z i) ∧ Antitone z ∧ L (ofFn x) (ofFn z) ∧ L (ofFn z) (ofFn y)}

private lemma closedLleft (y : Fin n → ℝ) :
    IsClosed {x : Fin n → ℝ | L (ofFn x) (ofFn y)} :=
  closed_forall (fun _ => closed_forall (fun ht =>
    isClosed_le (continuous_sum_map_ofFn _ (continuous_psi ht)) continuous_const))

private lemma closedLright (x : Fin n → ℝ) :
    IsClosed {y : Fin n → ℝ | L (ofFn x) (ofFn y)} :=
  closed_forall (fun _ => closed_forall (fun ht =>
    isClosed_le continuous_const (continuous_sum_map_ofFn _ (continuous_psi ht))))

private lemma compact_pathInterval (x : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i) :
    IsCompact (pathInterval x y) := by
  have hnn : IsClosed {z : Fin n → ℝ | ∀ i, 0 ≤ z i} :=
    closed_forall (fun i => isClosed_le continuous_const (continuous_apply i))
  have hanti : IsClosed {z : Fin n → ℝ | Antitone z} := by
    change IsClosed {z : Fin n → ℝ | ∀ i j, i ≤ j → z j ≤ z i}
    exact closed_forall (fun i => closed_forall (fun j => closed_forall (fun _ =>
      isClosed_le (continuous_apply j) (continuous_apply i))))
  have hbox : IsCompact (Icc (0 : Fin n → ℝ) (fun _ => (ofFn y).sum)) := isCompact_Icc
  apply hbox.of_isClosed_subset
  · unfold pathInterval
    simp only [Set.setOf_and]
    exact hnn.inter (hanti.inter ((closedLright x).inter (closedLleft y)))
  · intro z hz
    obtain ⟨hn,_,_,hle⟩ := hz
    have hzn := nn_vector hn
    exact ⟨hn, fun i => (List.single_le_sum hzn (z i) (mem_ofFn.mpr ⟨i,rfl⟩)).trans
      (hle.sum_le hzn (nn_vector hy))⟩

private lemma path_between (a : Fin n → ℝ) (ha : a ∈ pathInterval x y)
    (b : Fin n → ℝ) (hb : b ∈ pathInterval x y)
    (hle : L (ofFn a) (ofFn b)) (hne : a ≠ b) :
    ∃ c ∈ pathInterval x y,
      L (ofFn a) (ofFn c) ∧ L (ofFn c) (ofFn b) ∧ a ≠ c ∧ c ≠ b := by
  have hnrev : ¬ L (ofFn b) (ofFn a) := fun h =>
    (firstRank_lt ha.1 hb.1 ha.2.1 hb.2.1 hle hne).asymm
      (firstRank_lt hb.1 ha.1 hb.2.1 ha.2.1 h hne.symm)
  obtain ⟨w,hw,hlen,haw,hwb,hwa,hbw⟩ :=
    L_between (nn_vector ha.1) (nn_vector hb.1) (by simp) hle hnrev
  obtain ⟨c,hc,hcs⟩ := sorted_vector w (hlen.trans List.length_ofFn)
  have hac := haw.perm (Perm.refl _) hc
  have hcb := hwb.perm hc (Perm.refl _)
  have hcn (i : Fin n) : 0 ≤ c i := hw.perm hc _ (mem_ofFn.mpr ⟨i,rfl⟩)
  refine ⟨c,⟨hcn,hcs,?_,?_⟩,hac,hcb,?_,?_⟩
  · exact fun t ht => (ha.2.2.1 t ht).trans (hac t ht)
  · exact fun t ht => (hcb t ht).trans (hb.2.2.2 t ht)
  · rintro rfl
    exact hwa (fun t _ => (psi_perm hc t).le)
  · rintro rfl
    exact hbw (fun t _ => (psi_perm hc t).ge)

/-- The choice of strict rank may depend on the order interval. -/
theorem continuous_path_by_rank (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxs : Antitone x) (hys : Antitone y) (hle : L (ofFn x) (ofFn y))
    (ρ : (Fin n → ℝ) → ℝ) (hc : Continuous ρ)
    (hs : ∀ a ∈ pathInterval x y, ∀ b ∈ pathInterval x y,
      L (ofFn a) (ofFn b) → a ≠ b → ρ a < ρ b) :
    ∃ γ : ℝ → Fin n → ℝ, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      (∀ t, γ t ∈ pathInterval x y) ∧
      (∀ s t : ℝ, s ≤ t → L (ofFn (γ s)) (ofFn (γ t))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ρ (γ t) = ρ x + (ρ y - ρ x) * t := by
  have hx' : x ∈ pathInterval x y := ⟨hx,hxs,fun _ _ => le_rfl,hle⟩
  have hy' : y ∈ pathInterval x y := ⟨hy,hys,hle,fun _ _ => le_rfl⟩
  exact compact_rank_path (compact_pathInterval x hy)
      (fun a b => L (ofFn a) (ofFn b))
      (fun _ _ _ => le_rfl)
      (fun h g t ht => (h t ht).trans (g t ht))
      (fun b => by rw [Set.setOf_or]; exact (closedLleft b).union (closedLright b))
      ρ hc hs path_between hx' hy' (fun _ ha => ha.2.2)

/-- The first elementary generating polynomial at 1 can serve as an affine
parameter. In particular, a nonconstant path is injective on [0,1]. -/
theorem continuous_path_rank (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxs : Antitone x) (hys : Antitone y) (hle : L (ofFn x) (ofFn y)) :
    ∃ γ : ℝ → Fin n → ℝ, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      (∀ t, Antitone (γ t) ∧ ∀ i, 0 ≤ γ t i) ∧
      (∀ s t : ℝ, s ≤ t → L (ofFn (γ s)) (ofFn (γ t))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, firstRank (γ t) = firstRank x + (firstRank y - firstRank x) * t := by
  obtain ⟨γ,hγ,h0,h1,hmem,hmono,haffine⟩ :=
    continuous_path_by_rank hx hy hxs hys hle firstRank (continuous_firstRank n)
      (fun _ ha _ hb => firstRank_lt ha.1 hb.1 ha.2.1 hb.2.1)
  exact ⟨γ,hγ,h0,h1,fun t => ⟨(hmem t).2.1,(hmem t).1⟩,hmono,haffine⟩

theorem continuous_path (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxs : Antitone x) (hys : Antitone y) (hle : L (ofFn x) (ofFn y)) :
    ∃ γ : ℝ → Fin n → ℝ, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      (∀ t, Antitone (γ t) ∧ ∀ i, 0 ≤ γ t i) ∧
      ∀ s t : ℝ, s ≤ t → L (ofFn (γ s)) (ofFn (γ t)) := by
  obtain ⟨γ,hγ,h0,h1,hmem,hmono,_⟩ := continuous_path_rank hx hy hxs hys hle
  exact ⟨γ,hγ,h0,h1,hmem,hmono⟩

end KL
#print axioms KL.continuous_path_rank
#print axioms KL.continuous_path
end

/- ======== 24   KLArea ======== -/

/-!
# An elementary primitive of the threshold sum

For a horizon M bounding the coordinates, the integrated threshold sum is
M times the first power sum minus one quarter of the second power sum.
This file uses only an explicit primitive and the mean value theorem.
-/

noncomputable section
namespace KL
open Set List Filter Topology

/-- Integrated threshold sum of one coordinate. -/
def areaTerm (u t : ℝ) : ℝ :=
  (2*t*psi t u + t^2 - (max (t-u) 0)^2)/4

private lemma areaTerm_low {t u : ℝ} (ht : 0 < t) (h : t ≤ u) :
    areaTerm u t = t^2 * (3/4 + Real.log u/2 - Real.log t/2) := by
  rw [areaTerm,psi_log ht h,max_eq_right (sub_nonpos.mpr h)]
  ring

private lemma areaTerm_high {t u : ℝ} (h : u ≤ t) :
    areaTerm u t = t*u - u^2/4 := by
  rw [areaTerm,psi,if_pos h,max_eq_left (sub_nonneg.mpr h)]
  ring

private lemma areaTerm_cont {u : ℝ} (hu : 0 ≤ u) :
    ContinuousOn (areaTerm u) (Ici 0) := by
  have hp : ContinuousOn (fun t => psi t u) (Ici 0) := by
    apply (Psi_contTime (x := [u]) (by simp [hu])).congr
    intro t _
    simp [Psi]
  have hm : Continuous (fun t : ℝ => max (t-u) 0) :=
    (continuous_id'.sub continuous_const).max continuous_const
  exact (((continuousOn_const.mul continuousOn_id).mul hp).add
    (continuousOn_id.pow 2) |>.sub
    (hm.pow 2).continuousOn).div_const 4

lemma areaTerm_deriv {u t : ℝ} (ht : 0 < t) :
    HasDerivAt (areaTerm u) (psi t u) t := by
  let f := fun s : ℝ => s^2 * (3/4 + Real.log u/2 - Real.log s/2)
  let g := fun s : ℝ => s*u - u^2/4
  have hf (h : t ≤ u) : HasDerivAt f (psi t u) t := by
    rw [psi_log ht h]
    apply ((((hasDerivAt_id' t).pow 2).fun_mul
      ((hasDerivAt_const t (3/4 + Real.log u/2)).fun_sub
        ((Real.hasDerivAt_log ht.ne').div_const 2)))).congr_deriv
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hg : HasDerivAt g u t :=
    (((hasDerivAt_id' t).mul_const u).sub_const (u^2/4)).congr_deriv (by ring)
  rcases lt_trichotomy t u with h|h|h
  · apply (hf h.le).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht,Iio_mem_nhds h] with s hs hs'
    exact areaTerm_low hs (le_of_lt hs')
  · subst u
    have hleft : HasDerivWithinAt (areaTerm t) (psi t t) (Iic t) t := by
      apply (hf le_rfl).hasDerivWithinAt.congr_of_eventuallyEq _ (areaTerm_low ht le_rfl)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht),self_mem_nhdsWithin]
        with s hs hs'
      exact areaTerm_low hs hs'
    have hright : HasDerivWithinAt (areaTerm t) (psi t t) (Ici t) t := by
      rw [show psi t t = t by simp [psi]]
      exact hg.hasDerivWithinAt.congr (fun _ hs => areaTerm_high hs) (areaTerm_high le_rfl)
    exact (hleft.union hright).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [psi,if_pos h.le]
    apply hg.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with s hs
    exact areaTerm_high (le_of_lt hs)

def area (x : List ℝ) (t : ℝ) := (x.map (fun u => areaTerm u t)).sum

lemma area_zero (x : List ℝ) (hx : NN x) : area x 0 = 0 := by
  induction x with
  | nil => rfl
  | cons u x ih =>
    obtain ⟨hu,hx'⟩ := nn_cons.mp hx
    change areaTerm u 0 + area x 0 = 0
    simp [areaTerm,ih hx',hu]

lemma area_high (x : List ℝ) {M : ℝ} (hx : ∀ u ∈ x, u ≤ M) :
    area x M = M*x.sum - sqSum x/4 := by
  induction x with
  | nil => simp [area,sqSum]
  | cons u x ih =>
    change areaTerm u M + area x M = _
    rw [areaTerm_high (hx u mem_cons_self),ih (fun v hv => hx v (mem_cons_of_mem _ hv))]
    simp only [sum_cons,sqSum,map_cons]
    ring

lemma area_cont {x : List ℝ} (hx : NN x) : ContinuousOn (area x) (Ici 0) := by
  induction x with
  | nil => exact continuousOn_const
  | cons u x ih =>
    obtain ⟨hu,hx'⟩ := nn_cons.mp hx
    exact (areaTerm_cont hu).add (ih hx')

lemma area_deriv (x : List ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (area x) (Psi x t) t := by
  induction x with
  | nil => exact hasDerivAt_const _ _
  | cons u x ih => exact (areaTerm_deriv (u := u) ht).fun_add ih

lemma area_diff_mono {x y : List ℝ} (hx : NN x) (hy : NN y) (hl : L x y) :
    MonotoneOn (fun t => area y t - area x t) (Ici 0) := by
  intro s hs t _ hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope
    (fun t => area y t - area x t) (fun t => Psi y t - Psi x t) hst
    (((area_cont hy).sub (area_cont hx)).mono (fun _ hu => le_trans hs hu.1))
    (fun t ht => (area_deriv y (lt_of_le_of_lt hs ht.1)).fun_sub
      (area_deriv x (lt_of_le_of_lt hs ht.1)))
  have hn := sub_nonneg.mpr (hl z (lt_of_le_of_lt hs hz.1))
  rw [he] at hn
  apply sub_nonneg.mp
  simpa using (le_div_iff₀ (sub_pos.mpr hst)).mp hn

/-- The quadratic rank at horizon M. -/
def quadRank (M : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  M*(ofFn x).sum - sqSum (ofFn x)/4

lemma continuous_quadRank (M : ℝ) (n : ℕ) : Continuous (quadRank M (n := n)) := by
  have h1 : Continuous (fun x : Fin n → ℝ => (ofFn x).sum) := by
    simp_rw [List.sum_ofFn]
    exact continuous_finset_sum _ (fun i _ => continuous_apply i)
  have h2 : Continuous (fun x : Fin n → ℝ => sqSum (ofFn x)) :=
    continuous_sum_map_ofFn _ (continuous_id'.pow 2)
  exact (continuous_const.mul h1).sub (h2.div_const 4)

end KL
#print axioms KL.area_high
#print axioms KL.area_diff_mono
end

/- ======== 25   KLGap ======== -/

/-!
# A lower bound for a second difference on a coordinate gap

For decreasing vectors and x i ≤ s < t ≤ y i the first i+1 entries of y
contribute a full logarithmic increment to the slope decrease. At most i
entries of x can contribute. This argument works across other coordinates.
-/

noncomputable section
namespace KL
open Set List

variable {n : ℕ} {x y : Fin n → ℝ} {s t h M : ℝ}

private lemma slope_full (hst : s < t) {u : ℝ} (hu : t ≤ u) :
    slopeTerm s u - slopeTerm t u = Real.log t - Real.log s := by
  rcases hu.eq_or_lt with he|hu
  · subst u
    simp [slopeTerm,hst]
  · simp [slopeTerm,hst.trans hu,hu]

private lemma slope_empty (hst : s < t) {u : ℝ} (hu : u ≤ s) :
    slopeTerm s u - slopeTerm t u = 0 := by
  simp [slopeTerm,hu.not_gt,(hu.trans hst.le).not_gt]

private lemma slope_interval (hs : 0 < s) (hst : s < t) (u : ℝ) :
    slopeTerm s u - slopeTerm t u ∈ Icc 0 (Real.log t - Real.log s) := by
  have hp := sub_nonneg.mpr (Real.log_le_log hs hst.le)
  rcases le_or_gt u s with h|h
  · rw [slope_empty hst h]
    exact ⟨le_rfl,hp⟩
  rcases le_or_gt t u with k|k
  · rw [slope_full hst k]
    exact ⟨hp,le_rfl⟩
  simp only [slopeTerm,if_pos h,if_neg k.not_gt,sub_zero,mem_Icc]
  exact ⟨sub_nonneg.mpr (Real.log_le_log hs h.le),
    sub_le_sub (Real.log_le_log (hs.trans h) k.le) le_rfl⟩

private lemma slope_gap (i : Fin n) (hxs : Antitone x) (hys : Antitone y)
    (hs : 0 < s) (hst : s < t) (hx : x i ≤ s) (hy : t ≤ y i) :
    slopeSum (ofFn x) s - slopeSum (ofFn x) t + (Real.log t - Real.log s) ≤
    slopeSum (ofFn y) s - slopeSum (ofFn y) t := by
  let D (u : ℝ) := slopeTerm s u - slopeTerm t u
  let c := Real.log t - Real.log s
  have hh (j : Fin n) : D (x j) + (if i = j then c else 0) ≤ D (y j) := by
    rcases lt_trichotomy i j with hij|hij|hij
    · rw [if_neg hij.ne,add_zero]
      exact (slope_empty hst ((hxs hij.le).trans hx)).le.trans
        (slope_interval hs hst _).1
    · subst j
      simp [D,c,slope_empty hst hx,slope_full hst hy]
    · rw [if_neg hij.ne',add_zero]
      exact (slope_interval hs hst _).2.trans (slope_full hst (hy.trans (hys hij.le))).ge
  have hq := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hh j)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true] at hq
  simpa only [D,c,slopeSum,map_ofFn,sum_ofFn,Function.comp_def,Finset.sum_sub_distrib] using hq

private lemma log_gap (hs : 0 < s) (hst : s < t) (ht : t ≤ M) :
    t - s ≤ M * (Real.log t - Real.log s) := by
  have ht' := hs.trans hst
  have h := Real.log_le_sub_one_of_pos (div_pos hs ht')
  rw [Real.log_div hs.ne' ht'.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h ht'.le
  rw [mul_sub t (s/t),mul_div_cancel₀ _ ht'.ne'] at h'
  exact le_trans (b := t * (Real.log t - Real.log s)) (by linarith)
    (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (Real.log_le_log hs hst.le)))

def gap (x y : Fin n → ℝ) (t : ℝ) := Psi (ofFn y) t - Psi (ofFn x) t
def gapSlope (x y : Fin n → ℝ) (t : ℝ) := slopeSum (ofFn y) t - slopeSum (ofFn x) t

lemma gap_cont (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    ContinuousOn (gap x y) (Ici 0) :=
  (Psi_contTime (nn_vector hy)).sub (Psi_contTime (nn_vector hx))

lemma gap_deriv (x y : Fin n → ℝ) (ht : 0 < t) :
    HasDerivAt (gap x y) (gapSlope x y t) t :=
  (Psi_derivTime _ ht).fun_sub (Psi_derivTime _ ht)

lemma gap_nonneg (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hl : L (ofFn x) (ofFn y)) (ht : 0 ≤ t) : 0 ≤ gap x y t := by
  rcases ht.eq_or_lt with h|h
  · subst t
    simp [gap,Psi_zero (nn_vector hx),Psi_zero (nn_vector hy)]
  exact sub_nonneg.mpr (hl t h)

lemma gap_slope_lower (i : Fin n) (hxs : Antitone x) (hys : Antitone y)
    (hs : 0 < s) (hst : s < t) (hx : x i ≤ s) (hy : t ≤ y i) (hM : y i ≤ M) :
    t - s ≤ M * (gapSlope x y s - gapSlope x y t) := by
  have htm := hy.trans hM
  apply (log_gap hs hst htm).trans
  apply mul_le_mul_of_nonneg_left _ ((hs.trans hst).le.trans htm)
  unfold gapSlope
  linarith only [slope_gap i hxs hys hs hst hx hy]

lemma second_gap (i : Fin n) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hxs : Antitone x) (hys : Antitone y) (ha : x i ≤ s)
    (hb : s + 2*h ≤ y i) (hh : 0 < h) (hM : y i ≤ M) :
    h^2 ≤ M * (2*gap x y (s+h) - gap x y s - gap x y (s+2*h)) := by
  have hs := (hx i).trans ha
  have hm : 0 < M := by linarith only [hs,hb,hh,hM]
  let U := fun v => gap x y v - gap x y (v+h)
  let U' := fun v => gapSlope x y v - gapSlope x y (v+h)
  have hu : ContinuousOn U (Icc s (s+h)) := by
    have hc := gap_cont hx hy
    exact (hc.mono (fun _ hv => hs.trans hv.1)).sub
      (hc.comp (continuousOn_id.add continuousOn_const)
        (fun v hv => add_nonneg (hs.trans hv.1) hh.le))
  have hu' (v : ℝ) (hv : v ∈ Ioo s (s+h)) : HasDerivAt U (U' v) v := by
    have hv' := hs.trans_lt hv.1
    have hd : HasDerivAt (fun t => gap x y (t+h)) (gapSlope x y (v+h)) v := by
      simpa only [Function.comp_def,mul_one] using
        (gap_deriv x y (add_pos hv' hh)).comp v ((hasDerivAt_id' v).add_const h)
    exact (gap_deriv x y hv').fun_sub hd
  obtain ⟨v,hv,hder⟩ := exists_hasDerivAt_eq_slope U U' (lt_add_of_pos_right s hh) hu hu'
  have hv0 := hs.trans_lt hv.1
  have ht := lt_add_of_pos_right v hh
  have hyv : v+h ≤ y i := by linarith only [hv.2,hb]
  have hlog := log_gap hv0 ht (hyv.trans hM)
  have hsl := slope_gap i hxs hys hv0 ht (ha.trans hv.1.le) hyv
  have hl : h ≤ M * U' v := by
    have hcomp : Real.log (v+h) - Real.log v ≤ U' v := by
      unfold U' gapSlope
      linarith only [hsl]
    exact (by simpa using hlog : h ≤ M * (Real.log (v+h) - Real.log v)).trans
      (mul_le_mul_of_nonneg_left hcomp hm.le)
  rw [hder,add_sub_cancel_left,← mul_div_assoc, le_div_iff₀ hh] at hl
  unfold U at hl
  rw [show s+h+h = s+2*h by ring] at hl
  linarith only [hl]

lemma weighted_gap (i : Fin n) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hxs : Antitone x) (hys : Antitone y) (hl : L (ofFn x) (ofFn y))
    (ha : min (x i) (y i) ≤ s) (hb : s + 2*h ≤ max (x i) (y i))
    (hh : 0 < h) (hM : max (x i) (y i) ≤ M) :
    h^2 ≤ M * (gap x y s + 2*gap x y (s+h) + gap x y (s+2*h)) := by
  have hs := (le_min (hx i) (hy i)).trans ha
  have hm := ((hx i).trans (le_max_left _ _)).trans hM
  rcases le_total (x i) (y i) with hxy | hxy
  · rw [min_eq_left hxy] at ha
    rw [max_eq_right hxy] at hb hM
    apply (second_gap i hx hy hxs hys ha hb hh hM).trans
    apply mul_le_mul_of_nonneg_left _ hm
    linarith only [gap_nonneg hx hy hl hs,
      gap_nonneg hx hy hl (show 0 ≤ s+2*h by linarith only [hs,hh])]
  · rw [min_eq_right hxy] at ha
    rw [max_eq_left hxy] at hb hM
    apply (second_gap i hy hx hys hxs ha hb hh hM).trans
    apply mul_le_mul_of_nonneg_left _ hm
    have hn := gap_nonneg hx hy hl (add_nonneg hs hh.le)
    unfold gap at hn ⊢
    linarith only [hn]

end KL
#print axioms KL.second_gap
end

/- ======== 26   KLCubic ======== -/

/-!
# An integrated second-difference estimate with constant 24

On a gap of half-width h, write A for the primitive of the nonnegative
threshold difference D. The derivative of F(s)=M(A(m+s)-A(m-s)) is
nonnegative and its second derivative has one of two fixed signs.
-/

noncomputable section
namespace KL
open Set List

private lemma mono_interval {f g : ℝ → ℝ} {h : ℝ}
    (hc : ContinuousOn f (Icc 0 h))
    (hd : ∀ s ∈ Ioo (0:ℝ) h, HasDerivAt f (g s) s)
    (hn : ∀ s ∈ Ioo (0:ℝ) h, 0 ≤ g s) :
    MonotoneOn f (Icc 0 h) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl|hab
  · exact le_rfl
  have hs : Ioo a b ⊆ Ioo 0 h := fun _ ht =>
    ⟨ha.1.trans_lt ht.1,ht.2.trans_le hb.2⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g hab
    (hc.mono (Icc_subset_Icc ha.1 hb.2)) (fun s h => hd s (hs h))
  have h0 := hn z (hs hz)
  rw [he] at h0
  apply sub_nonneg.mp
  simpa using (le_div_iff₀ (sub_pos.mpr hab)).mp h0

private lemma cubic_mvt {F G H : ℝ → ℝ} {h κ : ℝ} (hh : 0 < h)
    (hf : ContinuousOn F (Icc 0 h)) (hg : ContinuousOn G (Icc 0 h))
    (hfg : ∀ s ∈ Ioo (0:ℝ) h, HasDerivAt F (G s) s)
    (hgh : ∀ s ∈ Ioo (0:ℝ) h, HasDerivAt G (H s) s)
    (hgn : ∀ s ∈ Icc (0:ℝ) h, 0 ≤ G s)
    (hsgn : (κ = 1 ∧ ∀ s ∈ Ioo (0:ℝ) h, 2*s ≤ H s) ∨
            (κ = 2 ∧ ∀ s ∈ Ioo (0:ℝ) h, H s ≤ -(2*s))) :
    κ*h^3 ≤ 3 * (F h - F 0) := by
  have h0 := left_mem_Icc.mpr hh.le
  have h1 := right_mem_Icc.mpr hh.le
  have hd₂ (s : ℝ) : HasDerivAt (fun v : ℝ => v^2) (2*s) s := by
    simpa using hasDerivAt_pow 2 s
  have hd₃ (s : ℝ) : HasDerivAt (fun v : ℝ => v^3/3) (s^2) s := by
    apply ((hasDerivAt_pow 3 s).div_const 3).congr_deriv
    norm_num
  rcases hsgn with ⟨rfl,hp⟩|⟨rfl,hn⟩
  · have hmono : MonotoneOn (fun s => G s - s^2) (Icc 0 h) :=
      mono_interval (g := fun s => H s - 2*s) (hg.sub (continuousOn_id.pow 2))
        (fun s hs => (hgh s hs).fun_sub (hd₂ s)) (fun s hs => sub_nonneg.mpr (hp s hs))
    have hm : MonotoneOn (fun s => F s - s^3/3) (Icc 0 h) := by
      apply mono_interval (g := fun s => G s - s^2)
        (hf.sub ((continuousOn_id.pow 3).div_const 3))
        (fun s hs => (hfg s hs).fun_sub (hd₃ s))
      intro s hs
      have hc := hmono h0 (Ioo_subset_Icc_self hs) hs.1.le
      linarith only [hc,hgn 0 h0]
    linarith only [hm h0 h1 hh.le]
  · have hmono : MonotoneOn (fun s => -(G s + s^2)) (Icc 0 h) := by
      apply mono_interval (g := fun s => -(H s + 2*s)) (hg.add (continuousOn_id.pow 2)).neg
        (fun s hs => ((hgh s hs).fun_add (hd₂ s)).neg)
      intro s hs
      linarith only [hn s hs]
    have hm : MonotoneOn (fun s => F s + s^3/3 - s*h^2) (Icc 0 h) := by
      apply mono_interval (g := fun s => G s + s^2 - h^2)
        ((hf.add ((continuousOn_id.pow 3).div_const 3)).sub
          (continuousOn_id.mul continuousOn_const))
      · intro s hs
        exact ((hfg s hs).fun_add (hd₃ s)).fun_sub
          (((hasDerivAt_id' s).mul_const (h^2)).congr_deriv (by simp))
      intro s hs
      have hc := hmono (Ioo_subset_Icc_self hs) h1 hs.2.le
      linarith only [hc,hgn h h1]
    linarith only [hm h0 h1 hh.le]

private lemma symmetric_area {A D E : ℝ → ℝ} {m h M κ : ℝ}
    (ha : 0 ≤ m-h) (hh : 0 < h) (hb : m+h ≤ M)
    (hc : ContinuousOn A (Ici 0)) (hd : ContinuousOn D (Ici 0))
    (had : ∀ t : ℝ, 0 < t → HasDerivAt A (D t) t)
    (hde : ∀ t : ℝ, 0 < t → HasDerivAt D (E t) t)
    (hmono : MonotoneOn A (Ici 0)) (hz : A 0 = 0)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ D t)
    (hsgn : (κ = 1 ∧ ∀ s ∈ Ioo (0:ℝ) h, 2*s ≤ M*(E (m+s)-E (m-s))) ∨
            (κ = 2 ∧ ∀ s ∈ Ioo (0:ℝ) h, M*(E (m+s)-E (m-s)) ≤ -(2*s))) :
    κ*h^3 ≤ 3*M*A M := by
  let F := fun s => M*(A (m+s) - A (m-s))
  let G := fun s => M*(D (m+s) + D (m-s))
  let H := fun s => M*(E (m+s) - E (m-s))
  have hM : 0 ≤ M := by linarith only [ha,hh,hb]
  have hr (s : ℝ) (hs : s ∈ Icc (0:ℝ) h) : 0 ≤ m+s := by
    linarith only [ha,hh,hs.1]
  have hl (s : ℝ) (hs : s ∈ Icc (0:ℝ) h) : 0 ≤ m-s := by
    linarith only [ha,hs.2]
  have cr : ContinuousOn (fun s : ℝ => m+s) (Icc 0 h) :=
    continuousOn_const.add continuousOn_id
  have cl : ContinuousOn (fun s : ℝ => m-s) (Icc 0 h) :=
    continuousOn_const.sub continuousOn_id
  have hf : ContinuousOn F (Icc 0 h) :=
    continuousOn_const.mul ((hc.comp cr hr).sub (hc.comp cl hl))
  have hg : ContinuousOn G (Icc 0 h) :=
    continuousOn_const.mul ((hd.comp cr hr).add (hd.comp cl hl))
  have hpr (s : ℝ) (hs : s ∈ Ioo (0:ℝ) h) : 0 < m+s := by
    linarith only [ha,hh,hs.1]
  have hpl (s : ℝ) (hs : s ∈ Ioo (0:ℝ) h) : 0 < m-s := by
    linarith only [ha,hs.2]
  have hfg (s : ℝ) (hs : s ∈ Ioo (0:ℝ) h) : HasDerivAt F (G s) s := by
    have h₁ := (had _ (hpr s hs)).comp s ((hasDerivAt_id' s).const_add m)
    have h₂ := (had _ (hpl s hs)).comp s ((hasDerivAt_id' s).const_sub m)
    apply ((h₁.fun_sub h₂).const_mul M).congr_deriv
    unfold G
    ring
  have hgh (s : ℝ) (hs : s ∈ Ioo (0:ℝ) h) : HasDerivAt G (H s) s := by
    have h₁ := (hde _ (hpr s hs)).comp s ((hasDerivAt_id' s).const_add m)
    have h₂ := (hde _ (hpl s hs)).comp s ((hasDerivAt_id' s).const_sub m)
    apply ((h₁.fun_add h₂).const_mul M).congr_deriv
    unfold H
    ring
  have hgn (s : ℝ) (hs : s ∈ Icc (0:ℝ) h) : 0 ≤ G s :=
    mul_nonneg hM (add_nonneg (hpos _ (hr s hs)) (hpos _ (hl s hs)))
  apply (cubic_mvt hh hf hg hfg hgh hgn hsgn).trans
  have lo : 0 ≤ A (m-h) := hz ▸ hmono left_mem_Ici ha ha
  have hi : A (m+h) ≤ A M := hmono (hr h (right_mem_Icc.mpr hh.le)) hM hb
  have hs : A (m+h) - A (m-h) ≤ A M := by linarith only [lo,hi]
  unfold F
  rw [add_zero,sub_zero,sub_self,mul_zero,sub_zero,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

variable {n : ℕ} {x y : Fin n → ℝ} {M : ℝ}

/-- A coordinate estimate independent of the number of entries. -/
theorem cubic_rank_sides (i : Fin n) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hxs : Antitone x) (hys : Antitone y) (hl : L (ofFn x) (ofFn y))
    (hxm : ∀ j, x j ≤ M) (hym : ∀ j, y j ≤ M) :
    (if x i ≤ y i then 2 else 1)*|x i - y i|^3 ≤ 24*M*(quadRank M y - quadRank M x) := by
  let a := min (x i) (y i)
  let b := max (x i) (y i)
  let m := (a+b)/2
  let h := (b-a)/2
  have ha : 0 ≤ a := le_min (hx i) (hy i)
  have hab : a ≤ b := min_le_max
  have hb : b ≤ M := max_le (hxm i) (hym i)
  have em : m-h = a := by unfold m h; ring
  have ep : m+h = b := by unfold m h; ring
  have ha' : |x i - y i| = 2*h := by
    unfold h a b
    rcases le_total (x i) (y i) with hxy|hxy
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy),min_eq_left hxy,max_eq_right hxy]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy),min_eq_right hxy,max_eq_left hxy]
      ring
  let A := fun t => area (ofFn y) t - area (ofFn x) t
  have hnnx := nn_vector hx
  have hnny := nn_vector hy
  have hmono : MonotoneOn A (Ici 0) := area_diff_mono hnnx hnny hl
  have hz : A 0 = 0 := by simp [A,area_zero _ hnnx,area_zero _ hnny]
  have hM : 0 ≤ M := ha.trans (hab.trans hb)
  have hlx : ∀ u ∈ ofFn x, u ≤ M := by
    intro u hu
    obtain ⟨j,rfl⟩ := mem_ofFn.mp hu
    exact hxm j
  have hly : ∀ u ∈ ofFn y, u ≤ M := by
    intro u hu
    obtain ⟨j,rfl⟩ := mem_ofFn.mp hu
    exact hym j
  have hend : A M = quadRank M y - quadRank M x := by
    unfold A quadRank
    rw [area_high _ hly,area_high _ hlx]
  rw [ha',← hend]
  rcases hab.eq_or_lt with heq|hab
  · have hh : h = 0 := by linarith only [heq,em,ep]
    have hnon : 0 ≤ A M := hz ▸ hmono left_mem_Ici hM hM
    rw [hh]
    simpa using (show 0 ≤ 24*M*A M by positivity)
  have hh : 0 < h := by linarith only [em,ep,hab]
  have hc : ContinuousOn A (Ici 0) := (area_cont hnny).sub (area_cont hnnx)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt A (gap x y t) t :=
    (area_deriv _ ht).fun_sub (area_deriv _ ht)
  let κ : ℝ := if x i ≤ y i then 2 else 1
  have hsgn :
      (κ = 1 ∧ ∀ s ∈ Ioo (0:ℝ) h, 2*s ≤ M*(gapSlope x y (m+s)-gapSlope x y (m-s))) ∨
      (κ = 2 ∧ ∀ s ∈ Ioo (0:ℝ) h, M*(gapSlope x y (m+s)-gapSlope x y (m-s)) ≤ -(2*s)) := by
    rcases le_or_gt (x i) (y i) with hxy|hxy
    · right
      refine ⟨by simp [κ,hxy],?_⟩
      intro s hs
      have ex : m-h = x i := em.trans (min_eq_left hxy)
      have ey : m+h = y i := ep.trans (max_eq_right hxy)
      have hq := gap_slope_lower (s := m-s) (t := m+s) i hxs hys
        (by linarith only [hs.2,em,ha]) (by linarith only [hs.1])
        (by linarith only [ex,hs.2]) (by linarith only [ey,hs.2]) (hym i)
      linarith only [hq]
    · left
      refine ⟨by simp [κ,hxy.not_ge],?_⟩
      intro s hs
      have ex : m-h = y i := em.trans (min_eq_right hxy.le)
      have ey : m+h = x i := ep.trans (max_eq_left hxy.le)
      have hq := gap_slope_lower (s := m-s) (t := m+s) i hys hxs
        (by linarith only [hs.2,em,ha]) (by linarith only [hs.1])
        (by linarith only [ex,hs.2]) (by linarith only [ey,hs.2]) (hxm i)
      unfold gapSlope at hq ⊢
      linarith only [hq]
  have hbound := symmetric_area (m := m) (ha.trans_eq em.symm) hh (ep.le.trans hb)
    hc (gap_cont hx hy) hd (fun t ht => gap_deriv x y ht) hmono hz
    (fun _ ht => gap_nonneg hx hy hl ht) hsgn
  unfold κ at hbound
  linarith only [hbound]

theorem cubic_rank_bound (i : Fin n) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hxs : Antitone x) (hys : Antitone y) (hl : L (ofFn x) (ofFn y))
    (hxm : ∀ j, x j ≤ M) (hym : ∀ j, y j ≤ M) :
    |x i - y i|^3 ≤ 24*M*(quadRank M y - quadRank M x) := by
  have h := cubic_rank_sides i hx hy hxs hys hl hxm hym
  split at h
  · linarith only [h,show 0 ≤ |x i - y i|^3 by positivity]
  simpa only [one_mul] using h

/-- Moving upward in a sorted coordinate costs twice as much, in the
uniform estimate, as moving downward. -/
theorem cubic_upward_bound (i : Fin n) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hxs : Antitone x) (hys : Antitone y) (hl : L (ofFn x) (ofFn y))
    (hxm : ∀ j, x j ≤ M) (hym : ∀ j, y j ≤ M) :
    (y i - x i)^3 ≤ 12*M*(quadRank M y - quadRank M x) := by
  have h := cubic_rank_sides i hx hy hxs hys hl hxm hym
  split at h
  next hxy =>
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h
    linarith only [h]
  next hxy =>
    have hp := pow_pos (sub_pos.mpr (not_le.mp hxy)) 3
    rw [abs_of_pos (sub_pos.mpr (not_le.mp hxy))] at h
    linarith only [h,hp]

end KL

#print axioms KL.cubic_upward_bound

#print axioms KL.cubic_rank_bound
end

/- ======== 27   KLHolder ======== -/

/-!
# A dimension-independent one-third Hölder parameter

The inequality is stated after cubing, avoiding real powers and covering
the degenerate interval of length zero with exactly the same formula.
-/

noncomputable section
namespace KL
open List Set

variable {n : ℕ} {x y : Fin n → ℝ} {M : ℝ}

lemma quadRank_lt (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxs : Antitone x) (hys : Antitone y) (hl : L (ofFn x) (ofFn y))
    (hxm : ∀ j, x j ≤ M) (hym : ∀ j, y j ≤ M) (hne : x ≠ y) :
    quadRank M x < quadRank M y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hM := (hx i).trans (hxm i)
  have hp := pow_pos (abs_pos.mpr (sub_ne_zero.mpr hi)) 3
  have hc := cubic_rank_bound i hx hy hxs hys hl hxm hym
  by_contra! h
  exact (hp.trans_le hc).not_ge
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))

theorem holder_path (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxs : Antitone x) (hys : Antitone y) (hle : L (ofFn x) (ofFn y))
    (hM : (ofFn y).sum ≤ M) :
    ∃ γ : ℝ → Fin n → ℝ, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      (∀ t, Antitone (γ t) ∧ ∀ i, 0 ≤ γ t i) ∧
      (∀ s t : ℝ, s ≤ t → L (ofFn (γ s)) (ofFn (γ t))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, quadRank M (γ t) =
        quadRank M x + (quadRank M y - quadRank M x) * t) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin n,
        |γ s i - γ t i|^3 ≤ 24 * M * (quadRank M y - quadRank M x) * |s - t| := by
  have hbound (a : Fin n → ℝ) (ha : a ∈ pathInterval x y) (i : Fin n) : a i ≤ M := by
    have hn := nn_vector ha.1
    have hm := ha.2.2.2.sum_le hn (nn_vector hy)
    exact (List.single_le_sum hn _ (mem_ofFn.mpr ⟨i,rfl⟩)).trans (hm.trans hM)
  obtain ⟨γ,hγ,h0,h1,hmem,hmono,haffine⟩ :=
    continuous_path_by_rank hx hy hxs hys hle (quadRank M) (continuous_quadRank M n)
      (fun a ha b hb h => quadRank_lt ha.1 hb.1 ha.2.1 hb.2.1 h
        (hbound a ha) (hbound b hb))
  refine ⟨γ,hγ,h0,h1,fun t => ⟨(hmem t).2.1,(hmem t).1⟩,hmono,haffine,?_⟩
  have hsmall (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (hst : s ≤ t) (i : Fin n) :
      |γ s i - γ t i|^3 ≤ 24 * M * (quadRank M y - quadRank M x) * |s-t| := by
    have h := cubic_rank_bound i (hmem s).1 (hmem t).1 (hmem s).2.1 (hmem t).2.1
      (hmono s t hst) (hbound _ (hmem s)) (hbound _ (hmem t))
    rw [haffine s hs,haffine t ht] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    exact h.trans_eq (by ring)
  intro s hs t ht i
  rcases le_total s t with hst|hst
  · exact hsmall s t hs ht hst i
  · rw [abs_sub_comm (γ s i),abs_sub_comm s]
    exact hsmall t s ht hs hst i

end KL

#print axioms KL.quadRank_lt
#print axioms KL.holder_path
end

/- ======== 28   KLCells ======== -/

/-!
# Cell formulas for the normalized threshold gap

We compute the derivative on the entire positive half-line before giving
the formula on an individual cell. In particular a cell may include its
right endpoint, where some coordinates can be equal to the threshold.
-/

noncomputable section
namespace KL.Cell
open Set Filter Topology

def count (x : List ℝ) (a : ℝ) : ℕ :=
  (x.filter (fun u => decide (a < u))).length

def low (x : List ℝ) (a : ℝ) : ℝ :=
  (x.filter (fun u => decide (u ≤ a))).sum

def high (x : List ℝ) (a : ℝ) : ℝ :=
  (x.filter (fun u => decide (a < u))).prod

def d (x y : List ℝ) (a : ℝ) : ℝ := (count x a : ℝ) - count y a
def D (x y : List ℝ) (a : ℝ) : ℝ := low y a - low x a
def P (x y : List ℝ) (a : ℝ) : ℝ := high x a / high y a
def G (x y : List ℝ) (t : ℝ) : ℝ := (Psi y t - Psi x t) / t

def Gap (x y : List ℝ) (a t : ℝ) : Prop :=
  ∀ u ∈ x ++ y, a < u → t ≤ u

lemma high_pos (x : List ℝ) {a : ℝ} (ha : 0 ≤ a) : 0 < high x a := by
  induction x with
  | nil => simp [high]
  | cons u x ih =>
    by_cases hu : a < u
    · simpa [high, hu] using mul_pos (ha.trans_lt hu) ih
    · simpa [high, hu] using ih

lemma P_pos (x y : List ℝ) {a : ℝ} (ha : 0 ≤ a) : 0 < P x y a :=
  div_pos (high_pos x ha) (high_pos y ha)

lemma low_zero {x : List ℝ} (hx : NN x) : low x 0 = 0 := by
  induction x with
  | nil => simp [low]
  | cons u x ih =>
    obtain ⟨hu, ht⟩ := nn_cons.mp hx
    rcases hu.eq_or_lt with he | hp
    · subst u
      simpa [low] using ih ht
    · simpa [low, hp.not_ge] using ih ht

lemma D_zero {x y : List ℝ} (hx : NN x) (hy : NN y) : D x y 0 = 0 := by
  rw [D, low_zero hx, low_zero hy, sub_self]

private lemma norm_psi_hi {u t : ℝ} (ht : 0 < t) (h : t ≤ u) :
    psi t u / t = 1 + Real.log u - Real.log t := by
  rw [psi_log ht h, mul_div_cancel_left₀ _ ht.ne']

private lemma norm_psi_low {u t : ℝ} (h : u ≤ t) :
    psi t u / t = u / t := by rw [psi, if_pos h]

private lemma norm_psi_deriv {u t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => psi s u / s) (-min u t / t^2) t := by
  have hlo : HasDerivAt (fun s => u/s) (-u/t^2) t := by
    convert (hasDerivAt_const t u).div (hasDerivAt_id' t) ht.ne' using 1
    ring
  have hhi : HasDerivAt (fun s => 1 + Real.log u - Real.log s) (-t/t^2) t := by
    convert (Real.hasDerivAt_log ht.ne').const_sub (1 + Real.log u) using 1
    field_simp
  rcases lt_trichotomy u t with h | he | h
  · rw [min_eq_left h.le]
    apply hlo.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with s hs
    exact norm_psi_low (le_of_lt hs)
  · subst u
    rw [min_self]
    have hl : HasDerivWithinAt (fun s => psi s t / s) (-t/t^2) (Ioc 0 t) t :=
      hhi.hasDerivWithinAt.congr (fun _ hs => norm_psi_hi hs.1 hs.2)
        (norm_psi_hi ht le_rfl)
    have hr : HasDerivWithinAt (fun s => psi s t / s) (-t/t^2) (Ici t) t :=
      hlo.hasDerivWithinAt.congr (fun _ hs => norm_psi_low hs)
        (norm_psi_low le_rfl)
    apply (hl.union hr).hasDerivAt
    apply mem_of_superset (Ioi_mem_nhds ht)
    intro s hs
    exact (le_total s t).elim (fun hst => Or.inl ⟨hs,hst⟩) (fun hts => Or.inr hts)
  · rw [min_eq_right h.le]
    apply hhi.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht, Iio_mem_nhds h] with s hs hs'
    exact norm_psi_hi hs (le_of_lt hs')

def minSum (x : List ℝ) (t : ℝ) := (x.map (fun u => min u t)).sum

private lemma minSum_cons (u : ℝ) (x : List ℝ) (t : ℝ) :
    minSum (u::x) t = min u t + minSum x t := by simp [minSum]

lemma minSum_continuous (x : List ℝ) : Continuous (minSum x) := by
  induction x with
  | nil => exact continuous_const
  | cons u x ih => exact (continuous_const.min continuous_id').add ih

private lemma norm_Psi_deriv (x : List ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => Psi x s / s) (-minSum x t / t^2) t := by
  induction x with
  | nil =>
    simp only [Psi, minSum, List.map_nil, List.sum_nil, neg_zero, zero_div]
    exact hasDerivAt_const t (0:ℝ)
  | cons u x ih =>
    simp only [psi_cons, minSum_cons, neg_add, add_div]
    exact (norm_psi_deriv ht).fun_add ih

theorem G_deriv (x y : List ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (G x y) ((minSum x t - minSum y t) / t^2) t := by
  unfold G
  simp only [sub_div]
  convert ((norm_Psi_deriv y ht).fun_sub (norm_Psi_deriv x ht)) using 1
  ring

theorem G_continuousOn (x y : List ℝ) : ContinuousOn (G x y) (Ioi 0) :=
  fun _ ht => (G_deriv x y ht).continuousAt.continuousWithinAt

theorem G_deriv_continuousOn (x y : List ℝ) : ContinuousOn (deriv (G x y)) (Ioi 0) := by
  have h : ContinuousOn (fun t => (minSum x t - minSum y t) / t^2) (Ioi 0) :=
    ((minSum_continuous x).sub (minSum_continuous y)).continuousOn.div
      (continuous_id'.pow 2).continuousOn (fun _ ht => pow_ne_zero _ (ne_of_gt ht))
  exact h.congr (fun _ ht => (G_deriv x y ht).deriv)

private lemma one_cell (x : List ℝ) {a t : ℝ} (ha : 0 ≤ a) (hat : a < t)
    (hg : ∀ u ∈ x, a < u → t ≤ u) :
    Psi x t / t = low x a / t + (count x a:ℝ) * (1-Real.log t) + Real.log (high x a) ∧
    minSum x t = low x a + (count x a:ℝ) * t := by
  induction x with
  | nil => simp [Psi, low, count, high, minSum]
  | cons u x ih =>
    obtain ⟨hv, hm⟩ := ih (fun v hv => hg v (List.mem_cons_of_mem _ hv))
    rw [psi_cons, add_div, hv, minSum_cons, hm]
    by_cases hu : a < u
    · have htu := hg u (List.mem_cons_self ..) hu
      have hlo : low (u::x) a = low x a := by simp [low, hu.not_ge]
      have hc : count (u::x) a = count x a + 1 := by simp [count, hu]
      have hhi : high (u::x) a = u * high x a := by simp [high, hu]
      rw [hlo, hc, hhi, Real.log_mul (ha.trans_lt hu).ne' (high_pos x ha).ne',
        norm_psi_hi (ha.trans_lt hat) htu, min_eq_right htu, Nat.cast_add, Nat.cast_one]
      constructor <;> ring
    · have hut := (le_of_not_gt hu).trans hat.le
      have hlo : low (u::x) a = u + low x a := by simp [low, le_of_not_gt hu]
      have hc : count (u::x) a = count x a := by simp [count, hu]
      have hhi : high (u::x) a = high x a := by simp [high, hu]
      rw [hlo, hc, hhi, norm_psi_low hut, min_eq_left hut]
      constructor <;> ring

theorem cell_formula {x y : List ℝ} {a t : ℝ} (ha : 0 ≤ a) (hat : a < t)
    (hg : Gap x y a t) :
    G x y t = D x y a / t + d x y a * (Real.log t - 1) - Real.log (P x y a) ∧
    HasDerivAt (G x y) ((d x y a * t - D x y a) / t^2) t := by
  obtain ⟨hvx, hmx⟩ := one_cell x ha hat
    (fun u hu => hg u (List.mem_append.mpr (Or.inl hu)))
  obtain ⟨hvy, hmy⟩ := one_cell y ha hat
    (fun u hu => hg u (List.mem_append.mpr (Or.inr hu)))
  constructor
  · rw [G, sub_div, hvy, hvx, D, d, P, Real.log_div (high_pos x ha).ne' (high_pos y ha).ne']
    ring
  · convert G_deriv x y (ha.trans_lt hat) using 1
    rw [hmx, hmy, d, D]
    ring

#print axioms G_deriv
#print axioms G_deriv_continuousOn
#print axioms cell_formula

end KL.Cell
end

/- ======== 29   KLFinite ======== -/

/-!
# An algebraic test for the Klemeš orders

Normalize the difference by the threshold before differentiating.
The only interior candidates one needs are rational functions D/d
of the input data. There are no logarithms or radicals in FiniteTest.
-/

noncomputable section
namespace KL.Cell
open List Set Real Filter Topology

variable {x y : List ℝ} {a t : ℝ}

/-- There are at most length x + length y + 1 entries to check.
Repeated and zero entries may be retained. -/
def cuts (x y : List ℝ) := 0 :: (x ++ y)

def start (x y : List ℝ) : Prop :=
  count x 0 < count y 0 ∨ (count x 0 = count y 0 ∧ P x y 0 ≤ 1)

def candidate (x y : List ℝ) (a : ℝ) : ℝ := D x y a / d x y a

def testAt (x y : List ℝ) (a : ℝ) : Prop :=
  0 < d x y a → a < candidate x y a → Gap x y a (candidate x y a) →
    P x y a ≤ (candidate x y a) ^ (count x a - count y a)

def FiniteTest (x y : List ℝ) : Prop :=
  x.sum ≤ y.sum ∧ start x y ∧ ∀ a ∈ cuts x y, testAt x y a

lemma gap_zero (x y : List ℝ) : ∃ δ : ℝ, 0 < δ ∧ Gap x y 0 δ := by
  let s := (x ++ y).toFinset.filter (fun u => 0 < u)
  by_cases h : s.Nonempty
  · obtain ⟨a,ha,hm⟩ := Finset.exists_min_image s id h
    exact ⟨a,(Finset.mem_filter.mp ha).2,fun u hu hpos =>
      hm u (Finset.mem_filter.mpr ⟨mem_toFinset.mpr hu,hpos⟩)⟩
  · exact ⟨1,one_pos,fun u hu hpos => False.elim
      (h ⟨u,Finset.mem_filter.mpr ⟨mem_toFinset.mpr hu,hpos⟩⟩)⟩

lemma before (x y : List ℝ) (ht : 0 < t) :
    ∃ a ∈ cuts x y, a < t ∧ Gap x y a t := by
  obtain ⟨a,ha,hat,hm⟩ := peak (x := cuts x y) (fun u => u < t) ⟨0,mem_cons_self,ht⟩
  exact ⟨a,ha,hat,fun u hu hau => le_of_not_gt fun hut =>
    hau.not_ge (hm u (mem_cons_of_mem _ hu) hut)⟩

lemma Gap.shrink (h : Gap x y a t) {s : ℝ} (hs : s ≤ t) : Gap x y a s :=
  fun u hu h' => hs.trans (h u hu h')

lemma g_nonneg (ht : 0 < t) : 0 ≤ G x y t ↔ Psi x t ≤ Psi y t := by
  unfold G
  rw [le_div_iff₀ ht,zero_mul,sub_nonneg]

lemma near_zero (hx : NN x) (hy : NN y) (ht : 0 < t) (hg : Gap x y 0 t) :
    G x y t = d x y 0 * (log t - 1) - log (P x y 0) := by
  rw [(cell_formula le_rfl ht hg).1,D_zero hx hy,zero_div,zero_add]

lemma start_of_L (hx : NN x) (hy : NN y) (h : L x y) : start x y := by
  obtain ⟨δ,hδ,hg⟩ := gap_zero x y
  rcases lt_trichotomy (count x 0) (count y 0) with hlt|he|hgt
  · exact .inl hlt
  · have hn := (g_nonneg hδ).mpr (h δ hδ)
    rw [near_zero hx hy hδ hg, d, he, sub_self, zero_mul] at hn
    exact .inr ⟨he,(Real.log_nonpos_iff (P_pos x y le_rfl).le).mp (by linarith)⟩
  · have hd : 0 < d x y 0 := sub_pos.mpr (Nat.cast_lt.mpr hgt)
    let t := min δ (exp (log (P x y 0) / d x y 0))
    have ht : 0 < t := lt_min hδ (exp_pos _)
    have hl : log t ≤ log (P x y 0) / d x y 0 :=
      (log_le_iff_le_exp ht).mpr (min_le_right _ _)
    have hn := (g_nonneg ht).mpr (h t ht)
    rw [near_zero hx hy ht (hg.shrink (min_le_left _ _))] at hn
    linarith only [hn,hd,(le_div_iff₀ hd).mp hl]

lemma start_bound (hx : NN x) (hy : NN y) (h : start x y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → 0 ≤ G x y t := by
  obtain ⟨δ,hδ,hg⟩ := gap_zero x y
  rcases h with hlt|⟨he,hp⟩
  · have hd : d x y 0 < 0 := sub_neg.mpr (Nat.cast_lt.mpr hlt)
    refine ⟨min δ (exp (log (P x y 0) / d x y 0)),lt_min hδ (exp_pos _),?_⟩
    intro t ht hmin
    obtain ⟨htδ,he⟩ := le_min_iff.mp hmin
    have hl := (Real.log_le_iff_le_exp ht).mpr he
    rw [near_zero hx hy ht (hg.shrink htδ)]
    linarith only [hd,(le_div_iff_of_neg hd).mp hl]
  · refine ⟨δ,hδ,?_⟩
    intro t ht htδ
    rw [near_zero hx hy ht (hg.shrink htδ), d, he, sub_self, zero_mul]
    linarith only [Real.log_nonpos (P_pos x y le_rfl).le hp]

lemma end_bound (hx : NN x) (hy : NN y) (h : x.sum ≤ y.sum) :
    ∀ t : ℝ, 0 < t → y.sum ≤ t → 0 ≤ G x y t := by
  intro t ht hsum
  apply (g_nonneg ht).mpr
  have h1 : ∀ u ∈ x, u ≤ t := fun u hu => (single_le_sum hx u hu).trans (h.trans hsum)
  have h2 : ∀ u ∈ y, u ≤ t := fun u hu => (single_le_sum hy u hu).trans hsum
  rwa [Psi_eq_sum h1,Psi_eq_sum h2]

/-- Among all negative global minima take the first. This also handles
a whole interval of minimizers and minimizers at a repeated knot. -/
lemma first_minimum (hx : NN x) (hy : NN y) (hs : x.sum ≤ y.sum)
    (h0 : start x y) (hbad : ¬ L x y) :
    ∃ t : ℝ, 0 < t ∧ G x y t < 0 ∧ IsLocalMin (G x y) t ∧
      ∀ s : ℝ, 0 < s → s < t → G x y t < G x y s := by
  obtain ⟨δ,hδ,hlo⟩ := start_bound hx hy h0
  have hhi := end_bound hx hy hs
  unfold L at hbad
  push_neg at hbad
  obtain ⟨b,hb,hh⟩ := hbad
  have hbneg : G x y b < 0 := lt_of_not_ge fun h => hh.not_ge ((g_nonneg hb).mp h)
  have hdb : δ < b := lt_of_not_ge fun h => hbneg.not_ge (hlo b hb h)
  have hby : b < y.sum := lt_of_not_ge fun h => hbneg.not_ge (hhi b hb h)
  let I := Icc δ y.sum
  have hI : IsCompact I := isCompact_Icc
  have hsub : I ⊆ Ici (0:ℝ) := fun _ h => hδ.le.trans h.1
  have hc : ContinuousOn (G x y) I :=
    (((Psi_contTime hy).mono hsub).sub ((Psi_contTime hx).mono hsub)).div
      continuousOn_id (fun _ h => (hδ.trans_le h.1).ne')
  have hbi : b ∈ I := ⟨hdb.le,hby.le⟩
  obtain ⟨v,hv,hmin⟩ := hI.exists_isMinOn ⟨b,hbi⟩ hc
  let J := I ∩ G x y ⁻¹' {G x y v}
  have hJ : IsCompact J := hI.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hI.isClosed isClosed_singleton) inter_subset_left
  obtain ⟨t,⟨ht,he⟩,hfirst⟩ := hJ.exists_isMinOn ⟨v,hv,rfl⟩ continuousOn_id
  change G x y t = G x y v at he
  have ht0 := hδ.trans_le ht.1
  have hmin' : IsMinOn (G x y) I t := fun u hu => he.le.trans (hmin hu)
  have htneg := (hmin' hbi).trans_lt hbneg
  have hdt : δ < t := lt_of_not_ge fun h => htneg.not_ge (hlo t ht0 h)
  have hty : t < y.sum := lt_of_not_ge fun h => htneg.not_ge (hhi t ht0 h)
  refine ⟨t,ht0,htneg,hmin'.isLocalMin
    (mem_of_superset (Ioo_mem_nhds hdt hty) Ioo_subset_Icc_self),?_⟩
  intro s hs0 hst
  rcases le_or_gt s δ with hsd|hds
  · exact htneg.trans_le (hlo s hs0 hsd)
  have hsi : s ∈ I := ⟨hds.le,(hst.trans hty).le⟩
  refine lt_of_le_of_ne (hmin' hsi) ?_
  intro heq
  exact hst.not_ge (hfirst (show s ∈ J from ⟨hsi,heq.symm.trans he⟩))

lemma cut_nonneg (hx : NN x) (hy : NN y) (ha : a ∈ cuts x y) : 0 ≤ a :=
  (nn_cons.mpr ⟨le_rfl,nn_append.mpr ⟨hx,hy⟩⟩ : NN (cuts x y)) a ha

/-- On a cell with positive excess d, stationary points are the
candidates. The logarithmic test there is just a product inequality. -/
lemma at_stationary (ha : 0 ≤ a) (hat : a < t) (hg : Gap x y a t)
    (hd : 0 < d x y a) (he : D x y a = d x y a * t) :
    0 ≤ G x y t ↔ P x y a ≤ t ^ (count x a - count y a) := by
  have ht := ha.trans_lt hat
  have hct : count y a ≤ count x a := Nat.cast_le (α := ℝ) |>.mp (sub_pos.mp hd).le
  have hval : G x y t = d x y a * log t - log (P x y a) := by
    rw [(cell_formula ha hat hg).1,he,mul_div_cancel_right₀ _ ht.ne']
    ring
  rw [hval,sub_nonneg,← Real.log_le_log_iff (P_pos x y ha) (pow_pos ht _),
    Real.log_pow,Nat.cast_sub hct]
  rfl

/-- A negative first minimum forces positive excess on the open cell
immediately to its left. The argument includes d = 0. -/
lemma excess (ha : 0 ≤ a) (hat : a < t) (hg : Gap x y a t)
    (he : D x y a = d x y a * t)
    (hfirst : ∀ s : ℝ, 0 < s → s < t → G x y t < G x y s) : 0 < d x y a := by
  by_contra! hle
  obtain ⟨s,has,hst⟩ := exists_between hat
  have hs := ha.trans_lt has
  have ht := hs.trans hst
  have hlt := hfirst s hs hst
  rw [(cell_formula ha hat hg).1,(cell_formula ha has (hg.shrink hst.le)).1,he,
    mul_div_cancel_right₀ _ ht.ne',mul_div_assoc] at hlt
  have hh := Real.log_le_sub_one_of_pos (div_pos ht hs)
  rw [Real.log_div ht.ne' hs.ne'] at hh
  linarith only [hlt,mul_le_mul_of_nonpos_left hh hle]

theorem L_iff_test {x y : List ℝ} (hx : NN x) (hy : NN y) :
    L x y ↔ FiniteTest x y := by
  constructor
  · intro h
    refine ⟨h.sum_le hx hy,start_of_L hx hy h,?_⟩
    intro a ha hd hat hg
    have ha0 := cut_nonneg hx hy ha
    have he : D x y a = d x y a * candidate x y a := by
      rw [candidate,mul_div_cancel₀ _ hd.ne']
    apply (at_stationary ha0 hat hg hd he).mp
    exact (g_nonneg (ha0.trans_lt hat)).mpr (h _ (ha0.trans_lt hat))
  · rintro ⟨hs,h0,hcheck⟩
    by_contra hbad
    obtain ⟨t,ht,hneg,hmin,hfirst⟩ := first_minimum hx hy hs h0 hbad
    obtain ⟨a,ha,hat,hg⟩ := before x y ht
    have ha0 := cut_nonneg hx hy ha
    have hdev := hmin.hasDerivAt_eq_zero (cell_formula ha0 hat hg).2
    have he : D x y a = d x y a * t :=
      (sub_eq_zero.mp ((div_eq_zero_iff.mp hdev).resolve_right (pow_ne_zero _ ht.ne'))).symm
    have hd := excess ha0 hat hg he hfirst
    have htc : candidate x y a = t := by
      rw [candidate,he,mul_div_cancel_left₀ _ hd.ne']
    have hp := hcheck a ha hd
    rw [htc] at hp
    exact hneg.not_ge ((at_stationary ha0 hat hg hd he).mpr (hp hat hg))

theorem FOrder_iff_test {x y : List ℝ} (hx : NN x) (hy : NN y) :
    FOrder x y ↔ FiniteTest x y := (L_iff_FOrder hx hy).symm.trans (L_iff_test hx hy)

end KL.Cell

#print axioms KL.Cell.L_iff_test
#print axioms KL.Cell.FOrder_iff_test
end

/- ======== 30   KLProbTriple ======== -/

/-!
# Two scores suffice in dimensions at most three at equal total mass

For a sorted triple the scores are minus the largest entry and the
product. Necessity is immediate from the two endpoints. Sufficiency
uses the logarithm tangent bound below the smallest coordinate and
the one-exception lemma above it. Padding by zeros covers the smaller
dimensions and permutations remove the sorting hypothesis.
-/

noncomputable section
namespace KL
open List

set_option maxHeartbeats 600000

private lemma triple_log_lower {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    t * (1 + Real.log u - Real.log t) ≤ psi t u := by
  rcases le_or_gt t u with h|h
  · exact (psi_log ht h).ge
  rw [psi, if_pos h.le]
  have hl := Real.log_le_sub_one_of_pos (div_pos hu ht)
  rw [Real.log_div hu.ne' ht.ne'] at hl
  have he := mul_le_mul_of_nonneg_left hl ht.le
  rw [mul_sub t (u/t), mul_div_cancel₀ _ ht.ne'] at he
  linarith only [he]

theorem L_triple_same_sum {a b c A B C : ℝ}
    (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hC : 0 ≤ C) (hCB : C ≤ B) (hBA : B ≤ A)
    (hs : a+b+c = A+B+C) :
    L [a,b,c] [A,B,C] ↔ A ≤ a ∧ a*b*c ≤ A*B*C := by
  have hb := hc.trans hcb
  have ha := hb.trans hba
  have hB := hC.trans hCB
  have hA := hB.trans hBA
  have hx : NN [a,b,c] := by simp [ha,hb,hc]
  have hy : NN [A,B,C] := by simp [hA,hB,hC]
  have hs' : [a,b,c].sum = [A,B,C].sum := by simpa [add_assoc] using hs
  constructor
  · intro h
    constructor
    · by_contra! hlt
      have hmiss : A ∉ [a,b,c] := by
        simp [hlt.ne', (hba.trans_lt hlt).ne', ((hcb.trans hba).trans_lt hlt).ne']
      obtain ⟨u,hu,hgt⟩ := large_entry hx h hs' (by simp) mem_cons_self hmiss
      simp only [mem_cons, not_mem_nil, or_false] at hu
      rcases hu with rfl|rfl|rfl <;> linarith
    · rcases hc.eq_or_lt with he|hc'
      · rw [← he, mul_zero]
        positivity
      have hb' := hc'.trans_le hcb
      have ha' := hb'.trans_le hba
      have hn := Cell.start_of_L hx hy h
      rcases hC.eq_or_lt with he|hC'
      · rw [← he] at hn
        by_cases hAp : 0 < A <;> by_cases hBp : 0 < B <;>
          simp [Cell.start, Cell.count, ha',hb',hc',hAp,hBp] at hn
      have hB' := hC'.trans_le hCB
      have hA' := hB'.trans_le hBA
      have hp : 0 < A*(B*C) := by positivity
      simpa [Cell.start, Cell.count, Cell.P, Cell.high,
        ha',hb',hc',hA',hB',hC',div_le_one hp,mul_assoc] using hn
  · rintro ⟨hmax,hprod⟩
    have hm : ∀ u ∈ [A,B,C], u ≤ A := by
      simp [hBA,hCB.trans hBA]
    apply barrier hx hy hc hm hs'.le
    · intro t ht htc
      have htb := htc.trans hcb
      have hta := htb.trans hba
      have hc' := ht.trans_le htc
      have hb' := ht.trans_le htb
      have ha' := ht.trans_le hta
      have hp : 0 < a*b*c := by positivity
      have hC' : 0 < C := by
        rcases hC.eq_or_lt with he|hlt
        · rw [← he, mul_zero] at hprod
          exact False.elim (hp.not_ge hprod)
        exact hlt
      have hB' := hC'.trans_le hCB
      have hA' := hB'.trans_le hBA
      have hl := Real.log_le_log hp hprod
      rw [Real.log_mul (mul_pos ha' hb').ne' hc'.ne',
        Real.log_mul (mul_pos hA' hB').ne' hC'.ne',
        Real.log_mul ha'.ne' hb'.ne', Real.log_mul hA'.ne' hB'.ne'] at hl
      simp only [Psi,map_cons,map_nil,sum_cons,sum_nil,add_zero]
      rw [psi_log ht hta,psi_log ht htb,psi_log ht htc]
      linarith only [mul_le_mul_of_nonneg_left hl ht.le, triple_log_lower hA' ht,
        triple_log_lower hB' ht, triple_log_lower hC' ht]
    · by_cases h : c < b ∧ b < A <;> simp [hmax.not_gt,h]

namespace Triple

def top (x : List ℝ) : ℝ := x.foldr max 0

def pad (x : List ℝ) : List ℝ := x ++ replicate (3-x.length) 0

lemma top_perm {x y : List ℝ} (p : x ~ y) : top x = top y := by
  unfold top
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [foldr_cons,ih]
  | swap a b xs => simp only [foldr_cons,max_left_comm b a]
  | trans _ _ h g => exact h.trans g

lemma pad_three {x : List ℝ} (hx : NN x) (hl : x.length ≤ 3) :
    ∃ a b c, pad x ~ [a,b,c] ∧ 0 ≤ c ∧ c ≤ b ∧ b ≤ a := by
  have h3 : (pad x).length = 3 := by simp only [pad,length_append,length_replicate]; omega
  have hn : NN (pad x) := nn_append.mpr ⟨hx,NN.repl le_rfl _⟩
  obtain ⟨a,u,p,hu⟩ := largest (x := pad x) (by intro h; simp [h] at h3)
  have h2 : u.length = 2 := by have he := p.length_eq; rw [h3,length_cons] at he; omega
  obtain ⟨b,v,q,hv⟩ := largest (x := u) (by intro h; simp [h] at h2)
  have h1 : v.length = 1 := by have he := q.length_eq; rw [h2,length_cons] at he; omega
  obtain ⟨c,rfl⟩ := length_eq_one_iff.mp h1
  have r := p.trans (q.cons a)
  exact ⟨a,b,c,r,hn.perm r c (by simp),hv c mem_cons_self,hu b (q.mem_iff.mpr mem_cons_self)⟩

lemma pad_L (x y : List ℝ) : L (pad x) (pad y) ↔ L x y := by
  have hp (z : List ℝ) (t : ℝ) (ht : 0 < t) : Psi (pad z) t = Psi z t := by
    simp [pad,psi,ht.le]
  constructor
  · intro h t ht
    simpa only [hp x t ht,hp y t ht] using h t ht
  · intro h t ht
    simpa only [hp x t ht,hp y t ht] using h t ht

lemma pad_top (x : List ℝ) : top (pad x) = top x := by
  have h (n : ℕ) : (replicate n (0:ℝ)).foldr max 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [replicate_succ,ih]
  simp [top,pad,foldr_append,h]

end Triple

open Triple in
/-- The same two scores apply simultaneously to all nonnegative
vectors of length at most three, with zero padding when necessary. -/
theorem L_small_same_sum {x y : List ℝ} (hx : NN x) (hy : NN y)
    (hl : x.length ≤ 3) (hl' : y.length ≤ 3) (hs : x.sum = y.sum) :
    L x y ↔ top y ≤ top x ∧ (pad x).prod ≤ (pad y).prod := by
  obtain ⟨a,b,c,p,hc,hcb,hba⟩ := pad_three hx hl
  obtain ⟨A,B,C,q,hC,hCB,hBA⟩ := pad_three hy hl'
  have hsum : a+b+c = A+B+C := by
    have he : [a,b,c].sum = [A,B,C].sum :=
      p.sum_eq.symm.trans ((show (pad x).sum = (pad y).sum by simp [pad,hs]).trans q.sum_eq)
    simpa [add_assoc] using he
  have he : L x y ↔ L [a,b,c] [A,B,C] :=
    (pad_L _ _).symm.trans ⟨fun h => h.perm p q, fun h => h.perm p.symm q.symm⟩
  rw [he, L_triple_same_sum hc hcb hba hC hCB hBA hsum,
    ← pad_top x, ← pad_top y,top_perm p,top_perm q,p.prod_eq,q.prod_eq]
  simp [top,max_eq_left hc,max_eq_left hcb,max_eq_left hba,
    max_eq_left hC,max_eq_left hCB,max_eq_left hBA,mul_assoc]

#print axioms L_triple_same_sum
#print axioms L_small_same_sum

end KL
end

/- ======== 31   KLHolderSharp ======== -/

/-!
# Optimality of the one-third exponent as an estimate from rank increments

The pairs are positive strictly decreasing triples of sum 3, arbitrarily
close to the constant triple. The statement does not rule out smoother
parameterizations of individual paths.
-/

noncomputable section
namespace KL
open List

private lemma tiny_cube {β C δ : ℝ} (hβ : 1/3 < β) (hC : 0 < C) (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ e < δ ∧ C*(28*e^3)^β < e := by
  let p := 3*β-1
  let B := C*28^β
  have hp : 0 < p := by unfold p; linarith
  have hB : 0 < B := mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)
  have hq := Real.rpow_pos_of_pos (one_div_pos.mpr hB) (1/p)
  obtain ⟨e,he,he'⟩ := exists_between (lt_min hδ hq)
  refine ⟨e,he,(lt_min_iff.mp he').1,?_⟩
  have h := Real.rpow_lt_rpow he.le (lt_min_iff.mp he').2 hp
  rw [← Real.rpow_mul (one_div_pos.mpr hB).le,div_mul_cancel₀ _ hp.ne', Real.rpow_one] at h
  have h' : B * (e^p) < 1 := by
    simpa [hB.ne'] using mul_lt_mul_of_pos_left h hB
  unfold B p at h'
  rw [Real.rpow_sub_one he.ne',← mul_div_assoc,div_lt_iff₀ he,one_mul] at h'
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 28) (by positivity),← mul_assoc,
    ← Real.rpow_natCast_mul he.le]
  norm_num
  exact h'

private lemma near_triplet {e : ℝ} (he : 0 < e) (he4 : e < 1/4) (M : ℝ) :
    ∃ x y : Fin 3 → ℝ, StrictAnti x ∧ StrictAnti y ∧
    (∀ i, 0 < x i ∧ 0 < y i ∧ |x i - 1| ≤ 3*e ∧ |y i - 1| ≤ 3*e) ∧
    (ofFn x).sum = 3 ∧ (ofFn y).sum = 3 ∧ L (ofFn x) (ofFn y) ∧
    e ≤ |x 0 - y 0| ∧
    quadRank M y - quadRank M x ∈ Set.Ioc 0 (28*e^3) ∧
    firstRank y - firstRank x ∈ Set.Ioc 0 (28*e^3) := by
  let u := e-e^2
  let x : Fin 3 → ℝ := ![1+3*e,1-e,1-2*e]
  let y : Fin 3 → ℝ := ![1+2*u,1+u,1-3*u]
  have hx : ofFn x = [1+3*e,1-e,1-2*e] := by simp [x,ofFn_succ]
  have hy : ofFn y = [1+2*u,1+u,1-3*u] := by simp [y,ofFn_succ]
  have hu : 0 < u := by unfold u; nlinarith
  have hue : u < e := by unfold u; nlinarith
  have hxs : StrictAnti x := by
    have h : (ofFn x).Pairwise (· > ·) := by
      rw [hx]
      simp only [pairwise_cons,mem_cons,not_mem_nil,or_false,
        forall_eq_or_imp,forall_eq,gt_iff_lt]
      exact ⟨⟨by linarith,by linarith⟩,by simp; linarith⟩
    exact pairwise_ofFn.mp h
  have hys : StrictAnti y := by
    have h : (ofFn y).Pairwise (· > ·) := by
      rw [hy]
      simp only [pairwise_cons,mem_cons,not_mem_nil,or_false,
        forall_eq_or_imp,forall_eq,gt_iff_lt]
      exact ⟨⟨by linarith,by linarith⟩,by simp; linarith⟩
    exact pairwise_ofFn.mp h
  have hclose : ∀ i, 0 < x i ∧ 0 < y i ∧ |x i - 1| ≤ 3*e ∧ |y i - 1| ≤ 3*e := by
    simp only [Fin.forall_fin_succ,x,y,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.forall_fin_zero,abs_le]
    repeat' first | constructor | linarith only [he,he4,hu,hue]
  have hgap : e ≤ |x 0 - y 0| := by
    change e ≤ |(1+3*e) - (1+2*u)|
    exact le_trans (by linarith : e ≤ (1+3*e) - (1+2*u)) (le_abs_self _)
  have hlt3 := pow_lt_pow_left₀ hue hu.le (by decide : (3:ℕ) ≠ 0)
  have hlt2 := pow_lt_pow_left₀ hue hu.le (by decide : (2:ℕ) ≠ 0)
  have hdiff : e^2-u^2 = e^3*(2-e) := by unfold u; ring
  have hprod : (1+3*e)*(1-e)*(1-2*e) < (1+2*u)*(1+u)*(1-3*u) := by
    have hpos : 0 < e^3 * (2-7*e) := mul_pos (by positivity) (by linarith)
    linarith only [hpos,hdiff,hlt3]
  have hl : L (ofFn x) (ofFn y) := by
    rw [hx,hy]
    apply (L_triple_same_sum (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by ring)).mpr
    exact ⟨by linarith,hprod.le⟩
  refine ⟨x,y,hxs,hys,hclose,?_,?_,hl,hgap,?_,?_⟩
  · rw [hx]; simp; ring
  · rw [hy]; simp; ring
  · have hr : quadRank M y - quadRank M x = 7/2*(e^2-u^2) := by
      unfold quadRank
      rw [hx,hy]
      simp [sqSum]
      ring
    rw [hr]
    constructor
    · linarith only [hlt2]
    · rw [hdiff]
      linarith only [show 0 < e^3 by positivity,show 0 < e^4 by positivity]
  · have hr : firstRank y - firstRank x = 14*(e^2-u^2)-6*e^3-6*u^3 := by
      simp [firstRank,Fin.prod_univ_succ,x,y]
      ring
    rw [hr]
    constructor
    · linarith only [hprod,hlt2]
    · rw [hdiff]
      linarith only [show 0 < e^3 by positivity,show 0 < u^3 by positivity,
        show 0 < e^4 by positivity]

/-- No exponent greater than 1/3 works for either rank, even locally
around (1,1,1) inside the strictly decreasing positive triples of sum 3. -/
theorem rank_exponent_sharp (M : ℝ) {β C δ : ℝ}
    (hβ : 1/3 < β) (hC : 0 < C) (hδ : 0 < δ) :
    ∃ x y : Fin 3 → ℝ, StrictAnti x ∧ StrictAnti y ∧
    (∀ i, 0 < x i ∧ 0 < y i ∧ |x i - 1| < δ ∧ |y i - 1| < δ) ∧
    (ofFn x).sum = 3 ∧ (ofFn y).sum = 3 ∧ L (ofFn x) (ofFn y) ∧
    0 < quadRank M y - quadRank M x ∧ 0 < firstRank y - firstRank x ∧
    C*(quadRank M y - quadRank M x)^β < |x 0 - y 0| ∧
    C*(firstRank y - firstRank x)^β < |x 0 - y 0| := by
  obtain ⟨e,he,he',htiny⟩ := tiny_cube hβ hC
    (lt_min (by norm_num : (0:ℝ) < 1/4) (by positivity : 0 < δ/3))
  obtain ⟨x,y,hxs,hys,hclose,hsx,hsy,hl,hgap,hq,hf⟩ :=
    near_triplet he (lt_min_iff.mp he').1 M
  have hlt : 3*e < δ := by linarith only [(lt_min_iff.mp he').2]
  have hpow (v : ℝ) (hv : v ∈ Set.Ioc 0 (28*e^3)) : C*v^β < |x 0 - y 0| :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv.1.le hv.2 (by linarith)) hC.le).trans_lt
      (htiny.trans_le hgap)
  refine ⟨x,y,hxs,hys,?_,hsx,hsy,hl,hq.1,hf.1,hpow _ hq,hpow _ hf⟩
  intro i
  obtain ⟨hp,hp',hd,hd'⟩ := hclose i
  exact ⟨hp,hp',hd.trans_lt hlt,hd'.trans_lt hlt⟩

end KL
#print axioms KL.rank_exponent_sharp
end

/- ======== 32   KLSharpBasic ======== -/

/-!
# The two clusters used to approach the cubic constant 24
-/

noncomputable section
namespace KL.Sharp

def c (k : ℕ) (s : ℝ) : ℝ := (1+s)^k
def w (k : ℕ) (s : ℝ) : ℝ := (1+s)^(k+1)
def q (k : ℕ) (s : ℝ) : ℝ := w k s - c k s - (c k s-1)/(k:ℝ)
def v (k : ℕ) (s : ℝ) : ℝ := s * Real.sqrt (w k s * (q k s / s^2))
def lam (k : ℕ) (s : ℝ) : ℝ := w k s + v k s
def d (k : ℕ) (s : ℝ) : ℝ :=
  2*lam k s - ((k:ℝ)+1)/(k:ℝ)*(c k s-1) - 1
def diff (k : ℕ) (s : ℝ) : ℝ :=
  ((k:ℝ)+1)*(c k s)^2 + (k:ℝ)*(d k s)^2 - 2*(k:ℝ)*(lam k s)^2 - 1
def coef (k : ℕ) : ℝ :=
  2*(k:ℝ)*((k:ℝ)+1)*((k:ℝ)+2+3*Real.sqrt (((k:ℝ)+1)/2))/3

end KL.Sharp
end

/- ======== 33   KLCluster ======== -/

/-!
# Two tightly packed groups giving the optimal cubic constant

The common coordinate one will be cancelled. In either group the m
equal coordinates at the centre compensate the other two levels, in
both the arithmetic and geometric means.
-/

noncomputable section
namespace KL.Sharp
open List Real

variable {k : ℕ} {s t : ℝ}

def mid (k : ℕ) (s : ℝ) := replicate (2*k) (lam k s)
def shell (k : ℕ) (s : ℝ) := replicate (k+1) (c k s) ++ replicate k (d k s)

/-- Geometry shared by both signs of the parameter. -/
structure Regular (k : ℕ) (s : ℝ) : Prop where
  count : 1 ≤ k
  param : 0 < 1+s
  ne : s ≠ 0
  radius : 0 < q k s
  middle : 0 < lam k s

lemma Regular.cp (h : Regular k s) : 0 < c k s := pow_pos h.param _
lemma Regular.wp (h : Regular k s) : 0 < w k s := pow_pos h.param _

lemma Regular.rad (h : Regular k s) : v k s ^ 2 = w k s * q k s := by
  have hpos := div_pos h.radius (sq_pos_of_ne_zero h.ne)
  rw [v,mul_pow,Real.sq_sqrt (mul_pos h.wp hpos).le]
  field_simp [h.ne]

lemma Regular.square (h : Regular k s) : lam k s ^ 2 = w k s * d k s := by
  have hk : (k:ℝ) ≠ 0 := (Nat.cast_pos.mpr h.count).ne'
  have hv := h.rad
  unfold q at hv
  unfold d lam
  field_simp at hv ⊢
  linarith only [hv]

lemma Regular.dp (h : Regular k s) : 0 < d k s :=
  pos_of_mul_pos_right ((sq_pos_of_ne_zero h.middle.ne').trans_eq h.square) h.wp.le

lemma Regular.sum (h : Regular k s) :
    (shell k s).sum = 1 + (mid k s).sum := by
  have hk : (k:ℝ) ≠ 0 := (Nat.cast_pos.mpr h.count).ne'
  simp only [shell,mid,sum_append,sum_replicate,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat,d]
  field_simp
  ring

lemma Regular.log (h : Regular k s) :
    ((k:ℝ)+1) * Real.log (c k s) + (k:ℝ) * Real.log (d k s) =
      2*k*Real.log (lam k s) := by
  have hv := congrArg Real.log h.square
  rw [Real.log_pow,Real.log_mul h.wp.ne' h.dp.ne'] at hv
  simp only [w,c,Real.log_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hv ⊢
  linear_combination -(k:ℝ) * hv

lemma Regular.low (h : Regular k s) (hs : s < 0) :
    d k s < lam k s ∧ lam k s < c k s ∧ c k s < 1 := by
  have hv : v k s < 0 := mul_neg_of_neg_of_pos hs (Real.sqrt_pos.mpr
    (mul_pos h.wp (div_pos h.radius (sq_pos_of_ne_zero h.ne))))
  have hw : lam k s < w k s := by rw [lam]; exact add_lt_of_neg_right _ hv
  have hc : w k s < c k s := by
    rw [w,pow_succ]
    exact mul_lt_of_lt_one_right h.cp (by linarith)
  refine ⟨?_,hw.trans hc,pow_lt_one₀ h.param.le (by linarith) (Nat.ne_of_gt h.count)⟩
  apply lt_of_mul_lt_mul_left _ h.wp.le
  rw [← h.square,sq]
  exact mul_lt_mul_of_pos_right hw h.middle

lemma Regular.high (h : Regular k s) (hs : 0 < s) :
    1 < c k s ∧ c k s < lam k s ∧ lam k s < d k s := by
  have hv : 0 < v k s := mul_pos hs (Real.sqrt_pos.mpr
    (mul_pos h.wp (div_pos h.radius (sq_pos_of_ne_zero h.ne))))
  have hw : w k s < lam k s := by rw [lam]; exact lt_add_of_pos_right _ hv
  have hc : c k s < w k s := by
    rw [w,pow_succ]
    exact lt_mul_of_one_lt_right h.cp (by linarith)
  refine ⟨one_lt_pow₀ (by linarith) (Nat.ne_of_gt h.count),hc.trans hw,?_⟩
  apply lt_of_mul_lt_mul_left _ h.wp.le
  rw [← h.square,sq]
  exact mul_lt_mul_of_pos_right hw h.middle

lemma Regular.mid_nn (h : Regular k s) : NN (mid k s) := NN.repl h.middle.le _
lemma Regular.shell_nn (h : Regular k s) : NN (shell k s) :=
  nn_append.mpr ⟨NN.repl h.cp.le _,NN.repl h.dp.le _⟩

def tangent (t u : ℝ) := t * (1 + Real.log u - Real.log t)

lemma tangent_le {u : ℝ} (hu : 0 < u) (ht : 0 < t) : tangent t u ≤ psi t u := by
  rcases le_or_gt t u with h|h
  · exact (psi_log ht h).ge
  rw [psi,if_pos h.le,tangent]
  have hl := Real.log_le_sub_one_of_pos (div_pos hu ht)
  rw [Real.log_div hu.ne' ht.ne'] at hl
  have he := mul_le_mul_of_nonneg_left hl ht.le
  rw [mul_sub t (u/t),mul_div_cancel₀ _ ht.ne'] at he
  linarith only [he]

lemma Regular.tangent_eq (h : Regular k s) (t : ℝ) :
    ((k:ℝ)+1)*tangent t (c k s) + (k:ℝ)*tangent t (d k s) =
    tangent t 1 + 2*k*tangent t (lam k s) := by
  unfold tangent
  rw [Real.log_one]
  linear_combination t*h.log

lemma Regular.low_order (h : Regular k s) (hs : s < 0) :
    L (1 :: mid k s) (shell k s) := by
  obtain ⟨hdl,hlc,hc1⟩ := h.low hs
  have hmax : ∀ u ∈ shell k s, u ≤ c k s := by
    intro u hu
    rcases mem_append.mp hu with hu|hu
    · exact (mem_replicate.mp hu).2.le
    exact (mem_replicate.mp hu).2.le.trans (hdl.trans hlc).le
  apply barrier (nn_cons.mpr ⟨zero_le_one,h.mid_nn⟩) h.shell_nn h.middle.le hmax
    (by rw [sum_cons,h.sum])
  · intro t ht htl
    have ht1 := htl.trans (hlc.trans hc1).le
    simp only [shell,mid,psi_cons,psi_append,psi_repl,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
      Nat.cast_ofNat,psi_log ht htl,psi_log ht ht1]
    change tangent t 1 + 2*k*tangent t (lam k s) ≤ _
    rw [← h.tangent_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left (tangent_le h.cp ht) (by positivity))
      (mul_le_mul_of_nonneg_left (tangent_le h.dp ht) (by positivity))
  exact at_most_one _ (fun _ hu _ => (mem_replicate.mp hu).2.le)

lemma Regular.high_order (h : Regular k s) (hs : 0 < s) :
    L (shell k s) (1 :: mid k s) := by
  obtain ⟨h1c,hcl,hld⟩ := h.high hs
  have hmax : ∀ u ∈ 1 :: mid k s, u ≤ lam k s :=
    forall_mem_cons.mpr ⟨(h1c.trans hcl).le,fun _ hu => (mem_replicate.mp hu).2.le⟩
  apply barrier h.shell_nn (nn_cons.mpr ⟨zero_le_one,h.mid_nn⟩) h.cp.le hmax
    (by rw [sum_cons,h.sum])
  · intro t ht htc
    have htd := htc.trans (hcl.trans hld).le
    simp only [shell,mid,psi_cons,psi_append,psi_repl,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
      Nat.cast_ofNat,psi_log ht htc,psi_log ht htd]
    change ((k:ℝ)+1)*tangent t (c k s) + (k:ℝ)*tangent t (d k s) ≤ _
    rw [h.tangent_eq]
    exact add_le_add (tangent_le one_pos ht)
      (mul_le_mul_of_nonneg_left (tangent_le h.middle ht) (by positivity))
  have he : ((shell k s).filter (fun u => decide (c k s < u ∧ u < lam k s))) = [] := by
    apply filter_eq_nil_iff.mpr
    intro u hu hv
    obtain ⟨h₁,h₂⟩ := of_decide_eq_true hv
    rcases mem_append.mp hu with hu|hu
    · exact h₁.not_ge (mem_replicate.mp hu).2.le
    exact h₂.not_ge (hld.le.trans (mem_replicate.mp hu).2.ge)
  rw [he]
  exact Nat.zero_le _

end KL.Sharp

#print axioms KL.Sharp.Regular.low_order
#print axioms KL.Sharp.Regular.high_order
end

/- ======== 34   KLClusterPair ======== -/

/-!
# Cancelling the common unit and locating the critical coordinate
-/

noncomputable section
namespace KL.Sharp
open List

variable {k : ℕ} {s : ℝ}

def row (m n p : ℕ) (a b c : ℝ) :=
  (replicate m a ++ replicate n b) ++ replicate p c

lemma row_struct {m n p N j : ℕ} {a b c M : ℝ}
    (hn : m+n+p = N) (hj : m ≤ j) (hj' : j < m+n)
    (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) (ha : a ≤ M)
    (i : Fin N) (hi : i.val = j) :
    ∃ x : Fin N → ℝ, ofFn x = row m n p a b c ∧
    (∀ l, 0 < x l) ∧ (∀ l, x l ≤ M) ∧ Antitone x ∧ x i = b := by
  let u := row m n p a b c
  have hu : u.length = N := by simp only [u,row,length_append,length_replicate,hn]
  have he : ∃ x : Fin N → ℝ, ofFn x = u := by
    rw [← hu]
    exact ⟨u.get, ofFn_get _⟩
  obtain ⟨x,hx⟩ := he
  have hm (l : Fin N) : c ≤ x l ∧ x l ≤ a := by
    have hl : x l ∈ u := hx ▸ mem_ofFn.mpr ⟨l,rfl⟩
    rcases mem_append.mp hl with h|h
    · rcases mem_append.mp h with h|h
      · rw [(mem_replicate.mp h).2]
        exact ⟨hcb.trans hba,le_rfl⟩
      rw [(mem_replicate.mp h).2]
      exact ⟨hcb,hba⟩
    rw [(mem_replicate.mp h).2]
    exact ⟨le_rfl,hcb.trans hba⟩
  have hw : (ofFn x).Pairwise (· ≥ ·) := by
    rw [hx]
    refine pairwise_append.mpr ⟨pairwise_append.mpr ⟨pairwise_replicate.mpr (.inr le_rfl),
      pairwise_replicate.mpr (.inr le_rfl),?_⟩,pairwise_replicate.mpr (.inr le_rfl),?_⟩
    · intro l hl r hr
      rw [(mem_replicate.mp hl).2,(mem_replicate.mp hr).2]
      exact hba
    intro l hl r hr
    rw [(mem_replicate.mp hr).2]
    rcases mem_append.mp hl with h|h
    · rw [(mem_replicate.mp h).2]
      exact hcb.trans hba
    rw [(mem_replicate.mp h).2]
    exact hcb
  refine ⟨x,hx,fun l => hc.trans_le (hm l).1,fun l => (hm l).2.trans ha,?_,?_⟩
  · intro l r hlr
    rcases hlr.eq_or_lt with rfl|h
    · exact le_rfl
    exact pairwise_ofFn.mp hw h
  have hix : i.val < (ofFn x).length := by simp
  change x ⟨i.val,_⟩ = b
  rw [← List.getElem_ofFn hix]
  simp only [hx]
  unfold u row
  rw [List.getElem_append_left (by simpa only [hi,length_append,length_replicate] using hj'),
    List.getElem_append_right (by simpa only [hi,length_replicate] using hj),List.getElem_replicate]

def leftRow (k : ℕ) (s : ℝ) :=
  row k (k+1) (2*k) (d k s) (c k s) (lam k (-s))
def rightRow (k : ℕ) (s : ℝ) :=
  row (2*k) (k+1) k (lam k s) (c k (-s)) (d k (-s))

lemma row_order (h : Regular k s) (l : Regular k (-s)) (hs : 0 < s) :
    L (leftRow k s) (rightRow k s) := by
  intro t ht
  have h₁ := h.high_order hs t ht
  have h₂ := l.low_order (neg_neg_of_pos hs) t ht
  simp only [leftRow,rightRow,row,shell,mid,psi_cons,psi_append] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

lemma row_sum (h : Regular k s) (l : Regular k (-s)) :
    (leftRow k s).sum = (rightRow k s).sum := by
  have h₁ := h.sum
  have h₂ := l.sum
  simp only [leftRow,rightRow,row,shell,mid,sum_append] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

lemma Regular.prod (h : Regular k s) : c k s ^ (k+1) * d k s ^ k = lam k s ^ (2*k) := by
  rw [pow_mul,h.square,mul_pow]
  unfold c w
  rw [← pow_mul,← pow_mul,Nat.mul_comm k (k+1)]

lemma row_prod (h : Regular k s) (l : Regular k (-s)) :
    (leftRow k s).prod = (rightRow k s).prod := by
  simp only [leftRow,rightRow,row,prod_append,prod_replicate]
  rw [← h.prod,← l.prod]
  ring

lemma row_sq (k : ℕ) (s : ℝ) :
    sqSum (leftRow k s) - sqSum (rightRow k s) = diff k s - diff k (-s) := by
  simp only [leftRow,rightRow,row,sqSum,map_append,map_replicate,sum_append,sum_replicate,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,diff]
  ring

lemma row_vectors (h : Regular k s) (l : Regular k (-s)) (hs : 0 < s) :
    ∃ (x y : Fin (4*k+1) → ℝ) (i : Fin (4*k+1)),
    ofFn x = leftRow k s ∧ ofFn y = rightRow k s ∧
    (∀ j, 0 < x j) ∧ (∀ j, 0 < y j) ∧ Antitone x ∧ Antitone y ∧
    (∀ j, x j ≤ d k s) ∧ (∀ j, y j ≤ d k s) ∧
    |x i - y i| = c k s - c k (-s) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.high hs
  obtain ⟨l₁,l₂,l₃⟩ := l.low (neg_neg_of_pos hs)
  have hc := l₃.trans h₁
  let i : Fin (4*k+1) := ⟨2*k,by omega⟩
  obtain ⟨x,hx,hxp,hxm,hxs,hxi⟩ := row_struct (m := k) (n := k+1) (p := 2*k)
    (j := 2*k) (by omega) (by omega) (by omega) l.middle (l₂.trans hc).le
    (h₂.trans h₃).le le_rfl i rfl
  obtain ⟨y,hy,hyp,hym,hys,hyi⟩ := row_struct (m := 2*k) (n := k+1) (p := k)
    (j := 2*k) (by omega) (by omega) (by omega) l.dp (l₁.trans l₂).le
    (hc.trans h₂).le h₃.le i rfl
  exact ⟨x,y,i,hx,hy,hxp,hyp,hxs,hys,hxm,hym,by rw [hxi,hyi,abs_of_pos (sub_pos.mpr hc)]⟩

end KL.Sharp

#print axioms KL.Sharp.row_vectors
#print axioms KL.Sharp.row_order
end

/- ======== 35   KLSharpAsym ======== -/

/-!
# The limiting cubic cost of a two-cluster construction

The expansion is exact with continuous remainders. In particular, the
square-root branch is the same from both sides of zero after factoring s.
-/

noncomputable section
namespace KL.Sharp
open Filter Topology Set

private def base (k : ℕ) : ℝ := (k:ℝ)*((k:ℝ)-1)/2

private def rem : ℕ → ℝ → ℝ :=
  Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 0) (fun k r s => (1+s)*r s + base k)

private lemma rem_succ (k : ℕ) (s : ℝ) : rem (k+1) s = (1+s)*rem k s + base k := rfl

private def second (k : ℕ) (s : ℝ) := base k + s*rem k s
private def first (k : ℕ) (s : ℝ) := (k:ℝ) + s*second k s
private def third (k : ℕ) (s : ℝ) := second k s - rem k s / (k:ℝ)
private def quot (k : ℕ) (s : ℝ) := ((k:ℝ)+1)/2 + s*third k s
private def rad (k : ℕ) (s : ℝ) := Real.sqrt (w k s * quot k s)

private lemma rem_zero (k : ℕ) :
    rem k 0 = (k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2)/6 := by
  induction k with
  | zero => simp [rem]
  | succ k ih =>
    rw [rem_succ,ih,base,Nat.cast_succ]
    ring

private lemma rem_cont (k : ℕ) : Continuous (rem k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    change Continuous (fun s => (1+s)*rem k s + base k)
    exact ((continuous_const.add continuous_id').mul ih).add continuous_const

private lemma second_cont (k : ℕ) : Continuous (second k) :=
  continuous_const.add (continuous_id'.mul (rem_cont k))

private lemma first_cont (k : ℕ) : Continuous (first k) :=
  continuous_const.add (continuous_id'.mul (second_cont k))

private lemma third_cont (k : ℕ) : Continuous (third k) :=
  (second_cont k).sub ((rem_cont k).div_const _)

private lemma quot_cont (k : ℕ) : Continuous (quot k) :=
  continuous_const.add (continuous_id'.mul (third_cont k))

private lemma w_cont (k : ℕ) : Continuous (w k) :=
  (continuous_const.add continuous_id').pow (k+1)

private lemma rad_cont (k : ℕ) : Continuous (rad k) :=
  ((w_cont k).mul (quot_cont k)).sqrt

private lemma first_eq (k : ℕ) (s : ℝ) :
    c k s = 1+s*first k s := by
  induction k with
  | zero => simp [c,first,second,base,rem]
  | succ k ih =>
    rw [show c (k+1) s = c k s * (1+s) by simp [c,pow_succ],ih]
    unfold first second
    rw [rem_succ]
    unfold base
    rw [Nat.cast_succ]
    ring

private lemma quot_eq {k : ℕ} (hk : 1 ≤ k) (s : ℝ) :
    q k s = s^2*quot k s := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [q,show w k s = c k s * (1+s) by simp [c,w,pow_succ],first_eq]
  unfold first quot third second base
  field_simp
  ring

private lemma rad_eq {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : s ≠ 0) :
    v k s = s*rad k s := by
  rw [v,quot_eq hk,mul_div_cancel_left₀ _ (pow_ne_zero _ hs)]
  rfl

theorem c_asym {k : ℕ} (_hk : 1 ≤ k) :
    Tendsto (fun s : ℝ => (c k s-1)/s) (𝓝[≠] 0) (𝓝 (k:ℝ)) := by
  have h : Tendsto (first k) (𝓝[≠] 0) (𝓝 (first k 0)) :=
    (first_cont k).continuousAt.continuousWithinAt
  rw [show first k 0 = k by simp [first]] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  rw [first_eq,add_sub_cancel_left,mul_div_cancel_left₀ _ hs']

theorem q_asym {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun s : ℝ => q k s/s^2) (𝓝[≠] 0) (𝓝 (((k:ℝ)+1)/2)) := by
  have h : Tendsto (quot k) (𝓝[≠] 0) (𝓝 (quot k 0)) :=
    (quot_cont k).continuousAt.continuousWithinAt
  rw [show quot k 0 = ((k:ℝ)+1)/2 by simp [quot]] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  rw [quot_eq hk,mul_div_cancel_left₀ _ (pow_ne_zero _ hs')]

private lemma diff_eq {k : ℕ} (hk : 1 ≤ k) (s : ℝ) :
    diff k s = 2*(k:ℝ)*(q k s+v k s)^2 - ((k:ℝ)+1)/k*(c k s-1)^2 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold diff d lam q
  field_simp
  ring

private def cost (k : ℕ) (s : ℝ) :=
  2*(k:ℝ)*(s*(quot k s)^2 + 2*quot k s*rad k s +
    third k s + first (k+1) s*quot k s) -
  ((k:ℝ)+1)/k*(2*(k:ℝ)*second k s + s*(second k s)^2)

private lemma cost_cont (k : ℕ) : Continuous (cost k) := by
  have hq := quot_cont k
  have hr := rad_cont k
  have ht := third_cont k
  have hf := first_cont (k+1)
  have hs := second_cont k
  unfold cost
  fun_prop

private lemma cost_zero {k : ℕ} (hk : 1 ≤ k) : cost k 0 = coef k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  simp [cost,coef,rad,quot,third,second,first,rem_zero,base,w]
  field_simp
  ring

private lemma cost_eq {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : s ≠ 0)
    (hw : 0 ≤ w k s * quot k s) : cost k s = diff k s / s^3 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hv : (rad k s)^2 = w k s * quot k s := Real.sq_sqrt hw
  rw [show w k s = c (k+1) s from rfl,first_eq] at hv
  have hv' : (rad k s)^2 = ((k:ℝ)+1)/2 +
      s*(third k s + first (k+1) s*quot k s) := by
    rw [hv]
    unfold quot
    ring
  rw [eq_div_iff (pow_ne_zero _ hs),diff_eq hk,quot_eq hk,rad_eq hk hs,
    first_eq,add_sub_cancel_left,first,cost]
  have he : ((k:ℝ)+1)/k*(k:ℝ)^2 = ((k:ℝ)+1)*k := by field_simp
  linear_combination -2*(k:ℝ)*s^2 * hv' + s^2 * he

theorem asymptotic {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun s : ℝ => diff k s/s^3) (𝓝[≠] 0) (𝓝 (coef k)) := by
  have h : Tendsto (cost k) (𝓝[≠] 0) (𝓝 (cost k 0)) :=
    (cost_cont k).continuousAt.continuousWithinAt
  rw [cost_zero hk] at h
  have hp : 0 < w k 0 * quot k 0 := by
    simp [w,quot]
    positivity
  have hh : ∀ᶠ s in 𝓝 (0:ℝ), 0 < w k s * quot k s :=
    ((w_cont k).mul (quot_cont k)).continuousAt.eventually (lt_mem_nhds hp)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds] with s hs hp'
  exact cost_eq hk hs hp'.le

/-- A second use of the same exact expansion. The one-sided extremizers
for upward discrepancies have the following cubic cost. -/
theorem upward_asymptotic {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun s : ℝ =>
      (((k:ℝ)+1)/k*(c k s-1)^2 - 2*k*q k s)/s^3)
      (𝓝[≠] 0) (𝓝 ((k:ℝ)*((k:ℝ)^2-1)/3)) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  let f := fun s : ℝ => ((k:ℝ)+1)/k*(2*k*second k s+s*(second k s)^2) - 2*k*third k s
  have hc : Continuous f := by
    have hu := second_cont k
    have hv := third_cont k
    unfold f
    fun_prop
  have hz : f 0 = (k:ℝ)*((k:ℝ)^2-1)/3 := by
    simp [f,second,third,base,rem_zero]
    field_simp
    ring
  have h : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := hc.continuousAt.continuousWithinAt
  rw [hz] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  rw [eq_div_iff (pow_ne_zero _ hs'),first_eq,add_sub_cancel_left,
    first,quot_eq hk,quot]
  unfold f
  have he : ((k:ℝ)+1)/k*(k:ℝ)^2 = ((k:ℝ)+1)*k := by field_simp
  linear_combination -s^2 * he

end KL.Sharp
#print axioms KL.Sharp.upward_asymptotic
#print axioms KL.Sharp.c_asym
#print axioms KL.Sharp.q_asym
#print axioms KL.Sharp.asymptotic
end

/- ======== 36   KLSharpLimit ======== -/

/-!
# Selecting a dimension and a small positive parameter

After normalizing by k³ the half-cost tends to 1/3. The construction uses
opposite signs for the two local perturbations, so the central difference
of the cubic costs is asymptotic to twice the one-sided coefficient.
-/

noncomputable section
namespace KL.Sharp
open Set Filter Topology

theorem lam_limit {k : ℕ} (hk : 1 ≤ k) : Tendsto (lam k) (𝓝[≠] 0) (𝓝 1) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hw : Tendsto (w k) (𝓝[≠] 0) (𝓝 1) := by
    simpa [w] using (hs.const_add 1).pow (k+1)
  simpa only [zero_mul,add_zero] using hw.add (hs.mul (hw.mul (q_asym hk)).sqrt)

theorem d_limit {k : ℕ} (hk : 1 ≤ k) : Tendsto (d k) (𝓝[≠] 0) (𝓝 1) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (c k) (𝓝[≠] 0) (𝓝 1) := by
    simpa [c] using (hs.const_add 1).pow k
  have h := (((lam_limit hk).const_mul 2).sub
    ((hc.sub_const 1).const_mul (((k:ℝ)+1)/(k:ℝ)))).sub_const 1
  norm_num at h
  exact h

private def normalized (z : ℝ) :=
  (1+z)*(1+2*z+3*Real.sqrt ((z+z^2)/2))/3

private lemma normalized_eq {k : ℕ} (hk : 1 ≤ k) :
    normalized (1/(k:ℝ)) = (coef k / 2)/(k:ℝ)^3 := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hr : Real.sqrt ((1/(k:ℝ)+(1/(k:ℝ))^2)/2) =
      Real.sqrt (((k:ℝ)+1)/2) / (k:ℝ) := by
    rw [show (1/(k:ℝ)+(1/(k:ℝ))^2)/2 = (((k:ℝ)+1)/2)/(k:ℝ)^2 by field_simp,
      Real.sqrt_div (by positivity),Real.sqrt_sq hp.le]
  unfold normalized coef
  rw [hr]
  field_simp

theorem choose_k {K : ℝ} (hK : K < 24) :
    ∃ k : ℕ, 1 ≤ k ∧ K * (coef k / 2) < (2*(k:ℝ))^3 := by
  have hc : Continuous normalized := by unfold normalized; fun_prop
  have h : Tendsto (fun k : ℕ => normalized (1/(k:ℝ))) atTop (𝓝 (1/3)) := by
    have hc' := (hc.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
    rw [show normalized 0 = 1/3 by simp [normalized]] at hc'
    exact hc'
  have hl := (h.const_mul K).eventually (gt_mem_nhds
    (show K*(1/3) < (8:ℝ) by linarith only [hK]))
  obtain ⟨k,hk,hlt⟩ := ((eventually_ge_atTop 1).and hl).exists
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  rw [normalized_eq hk,← mul_div_assoc,div_lt_iff₀ (by positivity)] at hlt
  exact ⟨k,hk,hlt.trans_eq (by ring)⟩

private lemma neg_zero :
    Tendsto (fun s : ℝ => -s) (𝓝[>] 0) (𝓝[≠] 0) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using hs.neg,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs'
  exact neg_ne_zero.mpr (show 0 < s from hs').ne'

theorem choose_gap {k : ℕ} {K : ℝ} (hk : 1 ≤ k)
    (hK : K * (coef k / 2) < (2*(k:ℝ))^3) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      K*d k s*((diff k s-diff k (-s))/4) < (c k s-c k (-s))^3 := by
  have hc := ((c_asym hk).mono_left (nhdsGT_le_nhdsNE 0)).add ((c_asym hk).comp neg_zero)
  have hf := ((asymptotic hk).mono_left (nhdsGT_le_nhdsNE 0)).add ((asymptotic hk).comp neg_zero)
  have hd := (d_limit hk).mono_left (nhdsGT_le_nhdsNE 0)
  have he := ((hd.const_mul K).mul (hf.div_const 4)).eventually_lt (hc.pow 3)
    (show K*1*((coef k+coef k)/4) < ((k:ℝ)+k)^3 by
      rw [mul_one,show (coef k+coef k)/4 = coef k / 2 by ring,
        show (k:ℝ)+k = 2*k by ring]
      exact hK)
  filter_upwards [self_mem_nhdsWithin,he] with s hs h
  have hp : 0 < s := hs
  change K*d k s*((diff k s/s^3 + diff k (-s)/(-s)^3)/4) <
    ((c k s - 1)/s + (c k (-s)-1)/(-s))^3 at h
  rw [show (-s)^3 = -s^3 by ring,div_neg_eq_neg_div,← sub_eq_add_neg,← sub_div,
      div_neg_eq_neg_div,← sub_eq_add_neg,← sub_div,sub_sub_sub_cancel_right,
      div_pow,div_right_comm,← mul_div_assoc,div_lt_div_iff_of_pos_right (by positivity)] at h
  exact h

end KL.Sharp

#print axioms KL.Sharp.choose_k
#print axioms KL.Sharp.choose_gap
#print axioms KL.Sharp.lam_limit
end

/- ======== 37   KLOptimalConstant ======== -/

/-!
# The uniform cubic constant is exactly 24

The lower bound uses pairs of strictly positive vectors having both the
same sum and the same product. Their common dimension can grow.
-/

noncomputable section
namespace KL
open List Filter Topology Sharp

private lemma eventually_regular {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, Regular k s := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hq := (q_asym hk).eventually (lt_mem_nhds
    (show 0 < ((k:ℝ)+1)/2 by positivity))
  have hl := (lam_limit hk).eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have ha := hs.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))
  filter_upwards [self_mem_nhdsWithin,hq,hl,ha] with s hne hq' hl' ha'
  have he : s ≠ 0 := hne
  have hqp := (lt_div_iff₀ (sq_pos_of_ne_zero he)).mp hq'
  rw [zero_mul] at hqp
  exact ⟨hk,by linarith,he,hqp,hl'⟩

private lemma neg_tendsto_zero_right :
    Tendsto (fun s : ℝ => -s) (𝓝[>] 0) (𝓝[≠] 0) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using hs.neg,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs'
  exact neg_ne_zero.mpr (show 0 < s from hs').ne'

theorem cubic_counterexample_equal_product (K : ℝ) (hK : K < 24) :
    ∃ (n : ℕ) (x y : Fin n → ℝ) (M : ℝ) (i : Fin n),
      (∀ j, 0 < x j) ∧ (∀ j, 0 < y j) ∧ Antitone x ∧ Antitone y ∧
      L (ofFn x) (ofFn y) ∧ (ofFn x).sum = (ofFn y).sum ∧ (ofFn x).prod = (ofFn y).prod ∧
      (∀ j, x j ≤ M) ∧ (∀ j, y j ≤ M) ∧
      K*M*(quadRank M y - quadRank M x) < |x i - y i|^3 := by
  obtain ⟨k,hk,hg⟩ := choose_k hK
  have hp := (eventually_regular hk).filter_mono (nhdsGT_le_nhdsNE 0)
  have hm := neg_tendsto_zero_right.eventually (eventually_regular hk)
  obtain ⟨s,hs,h,l,hgap⟩ :=
    ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
      (hp.and (hm.and (choose_gap hk hg)))).exists
  obtain ⟨x,y,i,hx,hy,hxp,hyp,hxs,hys,hxm,hym,hi⟩ := row_vectors h l hs
  refine ⟨_,x,y,d k s,i,hxp,hyp,hxs,hys,by rw [hx,hy]; exact row_order h l hs,
    by rw [hx,hy]; exact row_sum h l,by rw [hx,hy]; exact row_prod h l,hxm,hym,?_⟩
  rw [hi,quadRank,quadRank,hx,hy,row_sum h l,sub_sub_sub_cancel_left,← sub_div,row_sq]
  exact hgap

theorem cubic_counterexample (K : ℝ) (hK : K < 24) :
    ∃ (n : ℕ) (x y : Fin n → ℝ) (M : ℝ) (i : Fin n),
      (∀ j, 0 < x j) ∧ (∀ j, 0 < y j) ∧ Antitone x ∧ Antitone y ∧
      L (ofFn x) (ofFn y) ∧ (ofFn x).sum = (ofFn y).sum ∧
      (∀ j, x j ≤ M) ∧ (∀ j, y j ≤ M) ∧
      K*M*(quadRank M y - quadRank M x) < |x i - y i|^3 := by
  obtain ⟨n,x,y,M,i,a,b,c₁,d₁,e,f,_,g,h,l⟩ := cubic_counterexample_equal_product K hK
  exact ⟨n,x,y,M,i,a,b,c₁,d₁,e,f,g,h,l⟩

theorem optimal_cubic_constant (K : ℝ) :
    (∀ (n : ℕ) (x y : Fin n → ℝ) (M : ℝ) (i : Fin n),
      (∀ j, 0 ≤ x j) → (∀ j, 0 ≤ y j) → Antitone x → Antitone y →
      L (ofFn x) (ofFn y) → (∀ j, x j ≤ M) → (∀ j, y j ≤ M) →
      |x i - y i|^3 ≤ K*M*(quadRank M y - quadRank M x)) ↔ 24 ≤ K := by
  constructor
  · intro h
    by_contra! hK
    obtain ⟨n,x,y,M,i,hx,hy,hxs,hys,hl,_,hxm,hym,hg⟩ := cubic_counterexample K hK
    exact hg.not_ge (h n x y M i (fun j => (hx j).le) (fun j => (hy j).le)
      hxs hys hl hxm hym)
  intro hK n x y M i hx hy hxs hys hl hxm hym
  have h := cubic_rank_bound i hx hy hxs hys hl hxm hym
  have hnn : 0 ≤ M*(quadRank M y - quadRank M x) := by
    linarith only [h,show 0 ≤ |x i-y i|^3 by positivity]
  rw [mul_assoc] at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_right hK hnn)

end KL

#print axioms KL.cubic_counterexample_equal_product
#print axioms KL.cubic_counterexample
#print axioms KL.optimal_cubic_constant
end

/- ======== 38   KLProductRank ======== -/

/-!
# A cubic bound for the product rank

At the first truncation, the first two coefficient increments are
nonnegative and their sum is bounded by the total increment at 1.
-/

noncomputable section
namespace KL
open Set List Polynomial

variable {n : ℕ} {x y : Fin n → ℝ} {M : ℝ}

private lemma one_succ (x : List ℝ) (a : ℝ) (k : ℕ) :
    F (k+1) 1 (a :: x) = F (k+1) 1 x + a * F k 1 x := by
  have h : P 1 a = 1 + C a * X := by simp [P, Finset.sum_range_succ]
  unfold F
  rw [gen_cons,h,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul]

lemma first_two_coeff (x : List ℝ) :
    F 1 1 x = x.sum ∧ 2*F 2 1 x = x.sum^2 - sqSum x := by
  induction x with
  | nil => simp [F,gen,sqSum,coeff_one]
  | cons a x ih =>
    constructor
    · rw [one_succ x a 0,F_zero,ih.1,sum_cons,mul_one,add_comm]
    · rw [one_succ x a 1,ih.1,sum_cons]
      have hh : sqSum (a :: x) = a^2 + sqSum x := rfl
      rw [hh]
      linarith only [ih.2]

private lemma delta_two (h : FOrder (ofFn x) (ofFn y)) :
    (F 1 1 (ofFn y)-F 1 1 (ofFn x)) + (F 2 1 (ofFn y)-F 2 1 (ofFn x)) ≤
      firstRank y - firstRank x := by
  let p := gen 1 (ofFn y) - gen 1 (ofFn x)
  have hp (k : ℕ) : 0 ≤ p.coeff k := by
    unfold p
    rw [coeff_sub]
    exact sub_nonneg.mpr (h 1 le_rfl k)
  let m := p.natDegree+3
  have hm : p.natDegree < m := by unfold m; omega
  have hle : (∑ i ∈ Finset.range 3, p.coeff i) ≤ ∑ i ∈ Finset.range m, p.coeff i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by unfold m; omega))
      (fun i _ _ => hp i)
  have hzero : p.coeff 0 = 0 := by
    unfold p
    rw [coeff_sub]
    exact sub_eq_zero.mpr ((F_zero (ofFn y) 1).trans (F_zero (ofFn x) 1).symm)
  have he : firstRank y - firstRank x = ∑ i ∈ Finset.range m, p.coeff i := by
    rw [firstRank_eq,firstRank_eq,← eval_sub,eval_eq_sum_range' hm]
    simp
  rw [he]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,hzero,zero_add] at hle
  simpa only [p,coeff_sub,F] using hle

theorem quadRank_le_firstRank (M : ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hl : L (ofFn x) (ofFn y)) :
    quadRank M y - quadRank M x ≤ max M (1/2) * (firstRank y - firstRank x) := by
  have hxn := nn_vector hx
  have hyn := nn_vector hy
  have h := FOrder_of_L hxn hyn hl
  have hq := pow_le_pow_left₀ (List.sum_nonneg hxn) (hl.sum_le hxn hyn) 2
  let e1 := F 1 1 (ofFn y) - F 1 1 (ofFn x)
  let e2 := F 2 1 (ofFn y) - F 2 1 (ofFn x)
  have h1 : 0 ≤ e1 := sub_nonneg.mpr (h 1 le_rfl 1)
  have h2 : 0 ≤ e2 := sub_nonneg.mpr (h 1 le_rfl 2)
  calc
    _ ≤ M*e1 + (1/2)*e2 := by
      unfold quadRank e1 e2
      obtain ⟨hx1,hx2⟩ := first_two_coeff (ofFn x)
      obtain ⟨hy1,hy2⟩ := first_two_coeff (ofFn y)
      rw [hx1,hy1]
      linarith only [hx2,hy2,hq]
    _ ≤ max M (1/2)*e1 + max M (1/2)*e2 := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) h1)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) h2)
    _ ≤ _ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (delta_two h) (le_trans (by norm_num) (le_max_right _ _))

theorem cubic_firstRank_bound (i : Fin n) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hxs : Antitone x) (hys : Antitone y) (hl : L (ofFn x) (ofFn y))
    (hxm : ∀ j, x j ≤ M) (hym : ∀ j, y j ≤ M) :
    |x i - y i|^3 ≤ 24*M*max M (1/2)*(firstRank y - firstRank x) := by
  have hM := (hx i).trans (hxm i)
  rw [mul_assoc (24*M)]
  exact (cubic_rank_bound i hx hy hxs hys hl hxm hym).trans
    (mul_le_mul_of_nonneg_left (quadRank_le_firstRank M hx hy hl) (by positivity))

end KL

#print axioms KL.cubic_firstRank_bound
end

/- ======== 39   KLMode ======== -/

/-!
# Modes of the truncated exponential

At parameter r, a maximum term of P r v evaluated at r occurs at
floor (r * min v 1). When the parameter increases by one, each such
index stays put or increases by one.
-/

noncomputable section
namespace KL
open Polynomial Finset

def mode (r : ℕ) (v : ℝ) : ℕ := ⌊(r : ℝ) * min v 1⌋₊

lemma mode_le (r : ℕ) (v : ℝ) : mode r v ≤ r :=
  Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) (min_le_right _ _))

lemma mode_step (r : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    mode r v ≤ mode (r+1) v ∧ mode (r+1) v ≤ mode r v + 1 := by
  have hp : 0 ≤ min v 1 := le_min hv zero_le_one
  unfold mode
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  constructor
  · exact Nat.floor_mono (le_add_of_nonneg_right hp)
  · rw [← Nat.floor_add_one (mul_nonneg (Nat.cast_nonneg r) hp)]
    exact Nat.floor_mono (add_le_add_left (min_le_right _ _) _)

lemma mode_unbounded {v : ℝ} (hv : 0 < v) (k : ℕ) : ∃ r, k ≤ mode r v := by
  have hp : 0 < min v 1 := lt_min hv zero_lt_one
  obtain ⟨r, hr⟩ := exists_nat_gt ((k : ℝ) / min v 1)
  exact ⟨r, Nat.le_floor ((div_lt_iff₀ hp).mp hr).le⟩

private def mass (x : ℝ) (i : ℕ) := x^i / (i.factorial : ℝ)

private lemma mass_nonneg {x : ℝ} (hx : 0 ≤ x) (i : ℕ) : 0 ≤ mass x i :=
  div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)

private lemma mass_succ (x : ℝ) (i : ℕ) :
    ((i : ℝ) + 1) * mass x (i+1) = x * mass x i := by
  unfold mass
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h : 0 < (i : ℝ) + 1 := by positivity
  field_simp

private lemma mass_inc {x : ℝ} (hx : 0 ≤ x) {i j : ℕ}
    (hij : i ≤ j) (hj : (j : ℝ) ≤ x) :
    mass x i ≤ mass x j := by
  induction hij with
  | refl => exact le_rfl
  | @step j _ ih =>
    rw [Nat.cast_succ] at hj
    refine (ih (by linarith)).trans ?_
    apply (mul_le_mul_iff_right₀ (show 0 < (j : ℝ) + 1 by positivity)).mp
    rw [mass_succ]
    exact mul_le_mul_of_nonneg_right hj (mass_nonneg hx j)

private lemma mass_dec {x : ℝ} (hx : 0 ≤ x) {i j : ℕ}
    (hij : i ≤ j) (hi : x ≤ (i : ℝ) + 1) :
    mass x j ≤ mass x i := by
  induction hij with
  | refl => exact le_rfl
  | @step j hij ih =>
    refine le_trans ?_ ih
    apply (mul_le_mul_iff_right₀ (show 0 < (j : ℝ) + 1 by positivity)).mp
    rw [mass_succ]
    exact mul_le_mul_of_nonneg_right
      (hi.trans (add_le_add_right (Nat.cast_le.mpr hij) 1)) (mass_nonneg hx j)

private lemma mass_max (r : ℕ) {v : ℝ} (hv : 0 ≤ v) {i : ℕ} (hi : i ≤ r) :
    mass (r * v) i ≤ mass (r * v) (mode r v) := by
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hx := mul_nonneg hr hv
  rcases le_or_gt i (mode r v) with hm | hm
  · apply mass_inc hx hm
    exact (Nat.floor_le (mul_nonneg hr (le_min hv zero_le_one))).trans
      (mul_le_mul_of_nonneg_left (min_le_left v 1) hr)
  · have hv1 : v < 1 := by
      by_contra! h
      have he : mode r v = r := by simp [mode, min_eq_right h]
      omega
    apply mass_dec hx hm.le
    unfold mode
    rw [min_eq_left hv1.le]
    exact (Nat.lt_floor_add_one _).le

private lemma mass_neighbor {r j : ℕ} {v : ℝ} (hr : 1 ≤ r) (hv : 0 ≤ v)
    (hl : mode (r-1) v ≤ j) (hu : j ≤ mode r v) :
    mass (r * v) (mode r v) ≤ ((r : ℝ) + 1) * (1 + v) * mass (r * v) j := by
  have hstep := (mode_step (r-1) hv).2
  rw [Nat.sub_add_cancel hr] at hstep
  have hrv := mul_nonneg (Nat.cast_nonneg r) hv
  rcases hu.eq_or_lt with h | h
  · rw [← h]
    exact le_mul_of_one_le_left (mass_nonneg hrv _)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) r])
  · have he : mode r v = j+1 := by omega
    rw [he]
    calc
      _ ≤ ((j : ℝ) + 1) * mass (r * v) (j+1) :=
        le_mul_of_one_le_left (mass_nonneg hrv _) (by linarith [Nat.cast_nonneg (α := ℝ) j])
      _ = (r * v) * mass (r * v) j := mass_succ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by nlinarith [Nat.cast_nonneg (α := ℝ) r]) (mass_nonneg hrv _)

/-- The mode and its predecessor give a polynomial-factor lower estimate
for the whole truncated exponential, uniformly in the truncation order. -/
lemma mode_term {r j : ℕ} {v : ℝ} (hr : 1 ≤ r) (hv : 0 ≤ v)
    (hl : mode (r-1) v ≤ j) (hu : j ≤ mode r v) :
    (P r v).eval (r : ℝ) ≤ ((r : ℝ)+1)^2 * (1+v) * ((P r v).coeff j * (r : ℝ)^j) := by
  have he : (P r v).eval (r : ℝ) = ∑ i ∈ range (r+1), mass (r*v) i := by
    rw [P, eval_finset_sum]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [mass, eval_mul, eval_C, eval_pow, eval_X, mul_pow]
    ring
  have hj : (P r v).coeff j * (r : ℝ)^j = mass (r * v) j := by
    rw [coeff_P, if_pos (hu.trans (mode_le r v)), mass, mul_pow]
    ring
  rw [he, hj]
  calc
    _ ≤ ∑ _i ∈ range (r+1), mass (r*v) (mode r v) :=
      sum_le_sum (fun _ hi => mass_max r hv (Nat.le_of_lt_succ (mem_range.mp hi)))
    _ = ((r : ℝ)+1) * mass (r*v) (mode r v) := by simp [nsmul_eq_mul]
    _ ≤ ((r : ℝ)+1) * (((r : ℝ)+1) * (1+v) * mass (r*v) j) :=
      mul_le_mul_of_nonneg_left (mass_neighbor hr hv hl hu) (by positivity)
    _ = _ := by ring

end KL

#print axioms KL.mode_term
end

/- ======== 40   KLModeProduct ======== -/

/-!
# A near-maximal summand of a product of truncated exponentials

At each transition r-1 → r the sum of the individual maximizing degrees
can jump by more than one. Every integer in the gap can be realized by
choosing an old or a new degree in each factor. Its summand, even before
summing the other contributions to the same coefficient, controls the
whole evaluation up to a fixed polynomial in r.
-/

noncomputable section
namespace KL
open Polynomial

def modalDegree (r : ℕ) (x : List ℝ) (t : ℝ) : ℕ :=
  (x.map (fun u => mode r (u/t))).sum

def modalCost (x : List ℝ) (t : ℝ) : ℝ :=
  (x.map (fun u => 1 + u/t)).prod

lemma modalDegree_mono {x : List ℝ} {t : ℝ} (hx : NN x) (ht : 0 < t) :
    Monotone (fun r => modalDegree r x t) := by
  refine monotone_nat_of_le_succ fun r => ?_
  induction x with
  | nil => exact le_rfl
  | cons u x ih =>
    obtain ⟨hu,hx⟩ := nn_cons.mp hx
    exact Nat.add_le_add (mode_step r (div_nonneg hu ht.le)).1 (ih hx)

lemma modalCost_pos {x : List ℝ} {t : ℝ} (hx : NN x) (ht : 0 < t) :
    0 < modalCost x t := by
  induction x with
  | nil => exact one_pos
  | cons u x ih =>
    obtain ⟨hu,hx⟩ := nn_cons.mp hx
    exact mul_pos (add_pos_of_pos_of_nonneg one_pos (div_nonneg hu ht.le)) (ih hx)

private lemma split_degree {a b c d k : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (hl : a+c ≤ k) (hu : k ≤ b+d) :
    ∃ j l, a ≤ j ∧ j ≤ b ∧ c ≤ l ∧ l ≤ d ∧ k = j+l := by
  refine ⟨max a (k-d), k - max a (k-d), ?_⟩
  omega

private lemma rescale_term (r j : ℕ) (u t : ℝ) :
    (P r (u/t)).coeff j * (r:ℝ)^j = (P r u).coeff j * ((r:ℝ)/t)^j := by
  rw [coeff_P, coeff_P, div_pow, div_pow]
  split <;> ring

private lemma summand_le_F {x : List ℝ} {u : ℝ} (hu : 0 ≤ u) (hx : NN x) (r j l : ℕ) :
    (P r u).coeff j * F l r x ≤ F (j+l) r (u :: x) := by
  unfold F
  rw [gen_cons, coeff_mul]
  exact Finset.single_le_sum
    (f := fun p : ℕ × ℕ => (P r u).coeff p.1 * (gen r x).coeff p.2)
    (fun p _ => mul_nonneg (P_pos r hu _) (gen_pos r hx _))
    (Finset.mem_antidiagonal.mpr (show (j,l).1 + (j,l).2 = j+l from rfl))

theorem mode_product {x : List ℝ} {t : ℝ} {r k : ℕ}
    (hx : NN x) (ht : 0 < t) (hr : 1 ≤ r)
    (hl : modalDegree (r-1) x t ≤ k) (hu : k ≤ modalDegree r x t) :
    (gen r x).eval ((r:ℝ)/t) ≤ ((r:ℝ)+1)^(2*x.length) * modalCost x t *
      (F k r x * ((r:ℝ)/t)^k) := by
  induction x generalizing k with
  | nil =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hu
    simp [hk, gen, modalCost, F]
  | cons u x ih =>
    obtain ⟨hv,hx⟩ := nn_cons.mp hx
    have hvt := div_nonneg hv ht.le
    have hm : mode (r-1) (u/t) ≤ mode r (u/t) := by
      simpa only [Nat.sub_add_cancel hr] using (mode_step (r-1) hvt).1
    have hn : modalDegree (r-1) x t ≤ modalDegree r x t :=
      modalDegree_mono hx ht (Nat.sub_le _ _)
    change mode (r-1) (u/t) + modalDegree (r-1) x t ≤ k at hl
    change k ≤ mode r (u/t) + modalDegree r x t at hu
    obtain ⟨j,l,hj,hj',hl₁,hl₂,rfl⟩ := split_degree hm hn hl hu
    have he := mode_term hr hvt hj hj'
    rw [← eval_P_scaled, rescale_term] at he
    have hs := div_nonneg (Nat.cast_nonneg (α := ℝ) r) ht.le
    have he' := mul_le_mul he (ih hx hl₁ hl₂) (eval_gen_pos hx r hs).le
      ((eval_P_pos r hv hs).le.trans he)
    have hfactor : modalCost (u :: x) t = (1+u/t) * modalCost x t := rfl
    rw [gen_cons, eval_mul]
    refine he'.trans ?_
    rw [List.length_cons, Nat.mul_succ, pow_add, hfactor]
    have hcoeff := mul_le_mul_of_nonneg_right (summand_le_F hv hx r j l)
      (pow_nonneg hs (j+l))
    rw [pow_add] at hcoeff ⊢
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcoeff ?_)
    · exact le_of_eq (by ring)
    · have hcost := (modalCost_pos hx ht).le
      positivity

end KL

#print axioms KL.mode_product
end

/- ======== 41   KLSlopes ======== -/

/-!
# A window of separating slopes k/r

For a positive lower vector, the total maximizing degree divided by the
cutoff tends to a positive slope α. Every sample in a fixed window just
below α can be matched to a smaller cutoff s. The ratio s/r is close
enough to one to preserve any prescribed strict kernel gap.
-/

noncomputable section
namespace KL
open Polynomial

lemma F_mono_r {x : List ℝ} (hx : NN x) (k : ℕ) {s r : ℕ} (hsr : s ≤ r) :
    F k s x ≤ F k r x := by
  induction x generalizing k with
  | nil => exact le_rfl
  | cons u x ih =>
    obtain ⟨hu,hx⟩ := nn_cons.mp hx
    simp only [F, gen_cons, coeff_mul]
    refine Finset.sum_le_sum (fun p _ => mul_le_mul ?_ (ih hx p.2)
      (gen_pos _ hx p.2) (P_pos _ hu p.1))
    by_cases hps : p.1 ≤ s
    · simp [coeff_P, hps, hps.trans hsr]
    · rw [coeff_P, if_neg hps]
      exact P_pos _ hu _

def modalSlope (x : List ℝ) (t : ℝ) : ℝ := (x.map fun u => min (u/t) 1).sum

lemma modalDegree_bounds {x : List ℝ} {t : ℝ} (hx : NN x) (ht : 0 < t) (r : ℕ) :
    (r:ℝ) * modalSlope x t - x.length ≤ (modalDegree r x t : ℝ) ∧
    (modalDegree r x t : ℝ) ≤ (r:ℝ) * modalSlope x t := by
  induction x with
  | nil => simp [modalDegree, modalSlope]
  | cons u x ih =>
    obtain ⟨hu,hx⟩ := nn_cons.mp hx
    obtain ⟨hl,hh⟩ := ih hx
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (le_min (div_nonneg hu ht.le) zero_le_one)
    have hf : (mode r (u/t) : ℝ) ≤ r * min (u/t) 1 := Nat.floor_le hn
    have hg : (r:ℝ) * min (u/t) 1 < (mode r (u/t) : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [show modalDegree r (u::x) t = mode r (u/t) + modalDegree r x t from rfl,
        show modalSlope (u::x) t = min (u/t) 1 + modalSlope x t from rfl, List.length_cons]
    push_cast
    constructor <;> linarith only [hl,hh,hf,hg]

lemma modalSlope_le_length (x : List ℝ) (t : ℝ) : modalSlope x t ≤ x.length := by
  induction x with
  | nil => simp [modalSlope]
  | cons u x ih =>
    rw [show modalSlope (u::x) t = min (u/t) 1 + modalSlope x t from rfl, List.length_cons]
    push_cast
    linarith only [ih, min_le_right (u/t) 1]

lemma modalSlope_pos {x : List ℝ} {t : ℝ} (hx : NN x) (ht : 0 < t)
    (hp : ∃ u ∈ x, 0 < u) : 0 < modalSlope x t := by
  obtain ⟨u,hu,hu0⟩ := hp
  refine (lt_min (div_pos hu0 ht) zero_lt_one).trans_le (List.single_le_sum ?_ _ ?_)
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact le_min (div_nonneg (hx w hw) ht.le) zero_le_one
  · exact List.mem_map.mpr ⟨u,hu,rfl⟩

lemma slope_bridge {x : List ℝ} {t z z' : ℝ} (hx : NN x) (ht : 0 < t)
    (hp : ∃ u ∈ x, 0 < u) (hz : 0 ≤ z) (hzz : z < z') :
    ∃ a : ℝ, 0 < a ∧ a < modalSlope x t ∧
      ∀ S : ℕ, ∃ R : ℕ, ∀ k r : ℕ, R ≤ r → a * r < (k:ℝ) → k ≤ modalDegree r x t →
        ∃ s : ℕ, S ≤ s ∧ 1 ≤ s ∧ s ≤ r ∧ (r:ℝ) * z ≤ (s:ℝ) * z' ∧
          modalDegree (s-1) x t ≤ k ∧ k ≤ modalDegree s x t := by
  let α := modalSlope x t
  have hα : 0 < α := modalSlope_pos hx ht hp
  have hz' := hz.trans_lt hzz
  obtain ⟨a,hza,haα⟩ := exists_between
    ((div_lt_iff₀ hz').mpr (mul_lt_mul_of_pos_left hzz hα))
  have ha := (div_nonneg (mul_nonneg hα.le hz) hz'.le).trans_lt hza
  have hza' := (div_lt_iff₀ hz').mp hza
  refine ⟨a,ha,haα,fun S => ?_⟩
  obtain ⟨R,hR⟩ := exists_nat_gt ((S:ℝ)*α/a)
  refine ⟨R,fun k r hr hka hu => ?_⟩
  have hlow : (S:ℝ) * α < k := by
    rw [mul_comm a] at hka
    exact ((div_lt_iff₀ ha).mp (hR.trans_le (Nat.cast_le.mpr hr))).trans hka
  have hex : ∃ s, k ≤ modalDegree s x t := ⟨r,hu⟩
  let s := Nat.find hex
  have hks : k ≤ modalDegree s x t := Nat.find_spec hex
  have hks' : (k:ℝ) ≤ s * α := (Nat.cast_le.mpr hks).trans (modalDegree_bounds hx ht s).2
  have hs : S < s := Nat.cast_lt (α := ℝ) |>.mp
    ((mul_lt_mul_iff_left₀ hα).mp (hlow.trans_le hks'))
  have hsmin : modalDegree (s-1) x t < k :=
    Nat.lt_of_not_ge (Nat.find_min hex (show s-1 < s by omega))
  refine ⟨s,hs.le,by omega,Nat.find_min' hex hu,?_,hsmin.le,hks⟩
  apply (mul_le_mul_iff_left₀ hα).mp
  calc
    (r:ℝ) * z * α = α * z * r := by ring
    _ ≤ a * z' * r := mul_le_mul_of_nonneg_right hza'.le (Nat.cast_nonneg _)
    _ = a * r * z' := by ring
    _ ≤ k * z' := mul_le_mul_of_nonneg_right hka.le hz'.le
    _ ≤ s * α * z' := mul_le_mul_of_nonneg_right hks' hz'.le
    _ = s * z' * α := by ring

lemma slope_window_above {x : List ℝ} {t z z' : ℝ} (hx : NN x) (ht : 0 < t)
    (hp : ∃ u ∈ x, 0 < u) (hz : 0 ≤ z) (hzz : z < z')
    {L : ℝ} (hL : L < modalSlope x t) :
    ∃ a b : ℝ, 0 < a ∧ L < a ∧ a < b ∧ b ≤ (x.length:ℝ) ∧
      ∀ S : ℕ, ∃ R : ℕ, ∀ k r : ℕ, R ≤ r → a * r < (k:ℝ) → (k:ℝ) < b * r →
        ∃ s : ℕ, S ≤ s ∧ 1 ≤ s ∧ s ≤ r ∧ (r:ℝ) * z ≤ (s:ℝ) * z' ∧
          modalDegree (s-1) x t ≤ k ∧ k ≤ modalDegree s x t := by
  obtain ⟨c,hc,hcα,h⟩ := slope_bridge hx ht hp hz hzz
  obtain ⟨a,ha,haα⟩ := exists_between (max_lt hcα hL)
  obtain ⟨b,hab,hbα⟩ := exists_between haα
  obtain ⟨hca,hLa⟩ := max_lt_iff.mp ha
  refine ⟨a,b,hc.trans hca,hLa,hab,hbα.le.trans (modalSlope_le_length _ _),?_⟩
  intro S
  obtain ⟨N,hN⟩ := h S
  obtain ⟨R,hR⟩ := exists_nat_gt ((x.length:ℝ)/(modalSlope x t-b))
  refine ⟨max N R,fun k r hr hka hkb => ?_⟩
  obtain ⟨hNr,hRr⟩ := max_le_iff.mp hr
  apply hN k r hNr ((mul_le_mul_of_nonneg_right hca.le (Nat.cast_nonneg _)).trans_lt hka)
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (modalDegree_bounds hx ht r).1
  have hu := (div_lt_iff₀ (sub_pos.mpr hbα)).mp (hR.trans_le (Nat.cast_le.mpr hRr))
  linarith only [hkb,hu]

theorem slope_window {x : List ℝ} {t z z' : ℝ} (hx : NN x) (ht : 0 < t)
    (hp : ∃ u ∈ x, 0 < u) (hz : 0 ≤ z) (hzz : z < z') :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ (x.length:ℝ) ∧
      ∀ S : ℕ, ∃ R : ℕ, ∀ k r : ℕ, R ≤ r → a * r < (k:ℝ) → (k:ℝ) < b * r →
        ∃ s : ℕ, S ≤ s ∧ 1 ≤ s ∧ s ≤ r ∧ (r:ℝ) * z ≤ (s:ℝ) * z' ∧
          modalDegree (s-1) x t ≤ k ∧ k ≤ modalDegree s x t := by
  obtain ⟨a,b,ha,_,hab,hb,h⟩ :=
    slope_window_above hx ht hp hz hzz (modalSlope_pos hx ht hp)
  exact ⟨a,b,ha,hab,hb,h⟩

end KL

#print axioms KL.F_mono_r
#print axioms KL.slope_window
end

/- ======== 42   KLInfSmall ======== -/

/-!
# Uniform control near zero for infinite upper sequences

Each positive coordinate contributes one copy of -t log t to the
small-parameter expansion. A fixed prefix with more positive terms
than the length of X eventually dominates all the tests on X.
-/

noncomputable section
namespace KL
open Real List

private lemma prefix_mono_low {y : ℕ → ℝ} (hy : InfNN y) {t : ℝ} (ht : 0 < t) :
    Monotone (fun n => Psi (pref y n) t) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have hp : 0 ≤ psi t (y n) := by
    rw [psi_formula (hy n) ht]
    exact add_nonneg (le_min (hy n) ht.le) (mul_nonneg ht.le (le_max_right _ _))
  simp [pref_succ, hp, show Psi [] t = 0 by simp [Psi]]

private lemma prefix_low {y : ℕ → ℝ} (hy : InfNN y) (hinf : ∀ n : ℕ, ∃ i ≥ n, 0 < y i)
    (k : ℕ) :
    ∃ (m : ℕ) (b δ : ℝ), 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      t * (b - (k:ℝ) * log t) ≤ Psi (pref y m) t := by
  induction k with
  | zero => exact ⟨0,0,1,one_pos,fun t _ _ => by simp [Psi]⟩
  | succ k ih =>
    obtain ⟨n,b,δ,hδ,h⟩ := ih
    obtain ⟨i,hi,hy'⟩ := hinf n
    refine ⟨i+1,b+(1+log (y i)),min δ (y i),lt_min hδ hy',?_⟩
    intro t ht ht'
    obtain ⟨htδ,hty⟩ := le_min_iff.mp ht'
    have hle := (h t ht htδ).trans (prefix_mono_low hy ht hi)
    rw [pref_succ, psi_append,psi_cons, psi_log ht hty, show Psi [] t = 0 by simp [Psi]]
    push_cast
    linarith only [hle]

private lemma prefix_high (X : List ℝ) (hX : NN X) :
    ∃ b : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      Psi X t ≤ t * (b - X.length * log t) := by
  induction X with
  | nil => exact ⟨0,fun t _ _ => by simp [Psi]⟩
  | cons x X ih =>
    obtain ⟨_,hX⟩ := nn_cons.mp hX
    obtain ⟨b,hb⟩ := ih hX
    refine ⟨b + 1 + log (max x 1),?_⟩
    intro t ht ht1
    have h : psi t x ≤ t*(1+log (max x 1) - log t) := by
      rcases le_or_gt t x with htx|htx
      · rw [psi_log ht htx]
        apply mul_le_mul_of_nonneg_left _ ht.le
        linarith [Real.log_le_log (ht.trans_le htx) (le_max_left x 1)]
      · rw [psi,if_pos htx.le,max_eq_right (htx.le.trans ht1),log_one]
        apply htx.le.trans
        linarith only [mul_nonpos_of_nonneg_of_nonpos ht.le (Real.log_nonpos ht.le ht1)]
    rw [psi_cons,length_cons]
    push_cast
    linarith only [h,hb t ht ht1]

theorem small_prefix {y : ℕ → ℝ} (X : List ℝ) (hX : NN X) (hy : InfNN y)
    (hinf : ∀ n : ℕ, ∃ i ≥ n, 0 < y i) :
    ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → Psi X t ≤ Psi (pref y m) t := by
  obtain ⟨a,h⟩ := prefix_high X hX
  obtain ⟨m,b,δ,hδ,g⟩ := prefix_low hy hinf (X.length+1)
  refine ⟨m,min δ (min 1 (exp (b-a))),lt_min hδ (lt_min one_pos (exp_pos _)),?_⟩
  intro t ht ht'
  obtain ⟨htδ,hh⟩ := le_min_iff.mp ht'
  obtain ⟨ht1,he⟩ := le_min_iff.mp hh
  refine (h t ht ht1).trans (le_trans ?_ (g t ht htδ))
  apply mul_le_mul_of_nonneg_left _ ht.le
  have hl := Real.log_le_log ht he
  rw [Real.log_exp] at hl
  push_cast
  linarith

end KL

#print axioms KL.small_prefix
end

/- ======== 43   KLInfForward ======== -/

/-!
# The Klemeš inequalities for infinite nonnegative sequences

We use the upper-bound formulation of the two orders, which avoids
any summability assumption. A hypothetical strict violation by a finite
prefix persists if one positive entry is decreased slightly. This gives
strict kernel inequalities at every positive threshold. A directed open
cover and the small-threshold estimate reduce all of them to a single
finite prefix of the comparison sequence.
-/

noncomputable section
namespace KL
open List Set Real Filter Topology Polynomial

lemma strictMono_psi {t : ℝ} (ht : 0 < t) : StrictMono (psi t) := by
  intro a b hab
  rcases le_or_gt b t with hbt | htb
  · rw [psi, if_pos (hab.le.trans hbt), psi, if_pos hbt]
    exact hab
  rcases le_or_gt a t with hat | hta
  · rw [psi, if_pos hat, psi, if_neg htb.not_ge]
    have hp := mul_pos ht (Real.log_pos ((one_lt_div ht).mpr htb))
    linarith
  rw [psi_log ht hta.le, psi_log ht htb.le]
  apply mul_lt_mul_of_pos_left _ ht
  linarith only [Real.log_lt_log (ht.trans hta) hab]

lemma Psi_pref_mono {y : ℕ → ℝ} (hy : InfNN y) {t : ℝ} (ht : 0 < t) :
    Monotone (fun n => Psi (pref y n) t) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have hp : 0 ≤ psi t (y n) := by
    have h := (strictMono_psi ht).monotone (hy n)
    simpa [psi, ht.le] using h
  simp [pref_succ, hp, show Psi [] t = 0 by simp [Psi]]

private lemma continuous_F_head (w : List ℝ) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    Continuous (fun u : ℝ => F k r (u :: w)) := by
  simp_rw [F, gen_cons, Polynomial.coeff_mul]
  refine continuous_finset_sum _ (fun ij _ => ?_)
  have h : Continuous (fun u => (P r u).coeff ij.1) :=
    continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_P_coeff hr u ij.1).continuousAt)
  exact h.mul continuous_const

/-- A strict coefficient violation persists after we decrease one positive
entry of the finite vector. All kernel tests decrease strictly. -/
private lemma shrink_head {A : List ℝ} (hA : NN A) (hp : ∃ u ∈ A, 0 < u)
    {r k : ℕ} (hr : 1 ≤ r) {z : ℝ} (hbad : z < F k r A) :
    ∃ B : List ℝ, NN B ∧ z < F k r B ∧ ∀ t : ℝ, 0 < t → Psi B t < Psi A t := by
  obtain ⟨a, ha, ha0⟩ := hp
  have perm := List.perm_cons_erase ha
  have hnn := (nn_cons.mp (hA.perm perm)).2
  have hba : z < F k r (a :: A.erase a) := by
    unfold F
    rw [← gen_perm perm]
    exact hbad
  have hh : ∀ᶠ u : ℝ in 𝓝[<] a, z < F k r (u :: A.erase a) :=
    ((continuous_F_head _ hr k).continuousAt.tendsto.eventually_const_lt hba).filter_mono
      nhdsWithin_le_nhds
  have hi : ∀ᶠ u : ℝ in 𝓝[<] a, u ∈ Ioo 0 a := Ioo_mem_nhdsLT ha0
  obtain ⟨b, hb, hbf⟩ := (hi.and hh).exists
  refine ⟨b :: A.erase a, nn_cons.mpr ⟨hb.1.le, hnn⟩, hbf, fun t ht => ?_⟩
  rw [psi_perm perm t, psi_cons, psi_cons]
  exact add_lt_add_right (strictMono_psi ht hb.2) _

/-- A strict upper comparison by possibly different prefixes, uniformly
over any compact interval of positive thresholds. -/
private lemma uniform_prefix {y : ℕ → ℝ} {B : List ℝ} (hB : NN B) (hy : InfNN y)
    (hpoint : ∀ t : ℝ, 0 < t → ∃ m : ℕ, Psi B t < Psi (pref y m) t)
    {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    ∃ m : ℕ, ∀ t ∈ Icc δ a, Psi B t < Psi (pref y m) t := by
  let clamp := fun t : ℝ => max δ t
  have hc : Continuous clamp := continuous_const.max continuous_id'
  have hp (t : ℝ) : 0 < clamp t := hδ.trans_le (le_max_left _ _)
  have hct (C : List ℝ) (hC : NN C) : Continuous (Psi C ∘ clamp) :=
    (Psi_contTime hC).comp_continuous hc (fun t => (hp t).le)
  let U : ℕ → Set ℝ := fun m => {t | Psi B (clamp t) < Psi (pref y m) (clamp t)}
  have ho (m : ℕ) : IsOpen (U m) :=
    isOpen_lt (hct _ hB) (hct _ (nn_pref hy m))
  have hcover : Icc δ a ⊆ ⋃ m, U m := by
    intro t _
    exact Set.mem_iUnion.mpr (hpoint (clamp t) (hp t))
  have hdir : Directed (· ⊆ ·) U := by
    intro i j
    refine ⟨max i j, ?_, ?_⟩
    · intro t ht
      exact lt_of_lt_of_le ht (Psi_pref_mono hy (hp t) (le_max_left i j))
    · intro t ht
      exact lt_of_lt_of_le ht (Psi_pref_mono hy (hp t) (le_max_right i j))
  obtain ⟨m, hm⟩ := isCompact_Icc.elim_directed_cover U ho hcover hdir
  refine ⟨m, fun t ht => ?_⟩
  have hbt : Psi B (clamp t) < Psi (pref y m) (clamp t) := hm ht
  simpa only [clamp, max_eq_right ht.1] using hbt

private lemma strict_to_prefix {y : ℕ → ℝ} {B : List ℝ} (hB : NN B)
    (hy : InfNN y) (hinf : ∀ n : ℕ, ∃ i ≥ n, 0 < y i)
    (hpoint : ∀ t : ℝ, 0 < t → ∃ m : ℕ, Psi B t < Psi (pref y m) t) :
    ∃ m : ℕ, L B (pref y m) := by
  obtain ⟨m, δ, hδ, hlow⟩ := small_prefix B hB hy hinf
  let a := δ + B.sum
  have ha : 0 < a := add_pos_of_pos_of_nonneg hδ (List.sum_nonneg hB)
  have hb (u : ℝ) (hu : u ∈ B) : u ≤ a :=
    (List.single_le_sum hB u hu).trans (le_add_of_nonneg_left hδ.le)
  obtain ⟨n, hn⟩ := uniform_prefix hB hy hpoint hδ a
  let C := pref y (max m n)
  have hC : NN C := nn_pref hy _
  have hall (t : ℝ) (ht : 0 < t) (hta : t ≤ a) : Psi B t ≤ Psi C t := by
    rcases le_or_gt t δ with h | h
    · exact (hlow t ht h).trans (Psi_pref_mono hy ht (le_max_left m n))
    · exact (hn t ⟨h.le, hta⟩).le.trans (Psi_pref_mono hy ht (le_max_right m n))
  have hs : B.sum ≤ C.sum := by
    rw [← Psi_eq_sum hb]
    exact (hall a ha le_rfl).trans (Psi_sumBound _ ha)
  refine ⟨max m n, barrier hB hC ha.le (M := C.sum)
    (fun u hu => List.single_le_sum hC u hu) hs hall ?_⟩
  have hempty : (B.filter fun u => decide (a < u ∧ u < C.sum)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro u hu
    rw [decide_eq_true_eq]
    exact fun h => (hb u hu).not_gt h.1
  rw [hempty]
  decide

private lemma last_prefix {y : ℕ → ℝ} (hy : InfNN y)
    (hfin : ¬ ∀ n : ℕ, ∃ i ≥ n, 0 < y i) :
    ∃ m : ℕ, ∀ t : ℝ, 0 < t → ∀ n, Psi (pref y n) t ≤ Psi (pref y m) t := by
  push_neg at hfin
  obtain ⟨m, hm⟩ := hfin
  refine ⟨m, fun t ht n => ?_⟩
  rcases le_total n m with h | h
  · exact Psi_pref_mono hy ht h
  induction h with
  | refl => exact le_rfl
  | @step i h ih =>
    have hz : y i = 0 := le_antisymm (hm i h) (hy i)
    rw [pref_succ, psi_append, hz, psi_cons]
    simpa [psi, ht.le, show Psi [] t = 0 by simp [Psi]] using ih

theorem InfF_of_InfL {x y : ℕ → ℝ} (hx : InfNN x) (hy : InfNN y) (h : InfL x y) :
    InfF x y := by
  intro r hr k z hz n
  have hA := nn_pref hx n
  by_cases hinf : ∀ m : ℕ, ∃ i ≥ m, 0 < y i
  · by_cases hp : ∃ u ∈ pref x n, 0 < u
    · by_contra! hbad
      obtain ⟨B, hB, hb, hdec⟩ := shrink_head hA hp hr hbad
      have hpoint (t : ℝ) (ht : 0 < t) : ∃ m : ℕ, Psi B t < Psi (pref y m) t := by
        by_contra! hle
        exact (hdec t ht).not_ge (h t ht _ hle n)
      obtain ⟨m, hL⟩ := strict_to_prefix hB hy hinf hpoint
      exact hb.not_ge ((FOrder_of_L hB (nn_pref hy m) hL r hr k).trans (hz m))
    · push_neg at hp
      have hL : L (pref x n) (pref y 0) := by
        intro t ht
        have hs : (pref x n).sum = 0 := List.sum_eq_zero
          (fun u hu => le_antisymm (hp u hu) (hA _ hu))
        simpa [hs, show Psi [] t = 0 by simp [Psi]] using Psi_sumBound (pref x n) ht
      exact (FOrder_of_L hA (nn_pref hy 0) hL r hr k).trans (hz 0)
  · obtain ⟨m, hm⟩ := last_prefix hy hinf
    have hL : L (pref x n) (pref y m) := fun t ht => h t ht _ (hm t ht) n
    exact (FOrder_of_L hA (nn_pref hy m) hL r hr k).trans (hz m)

end KL

#print axioms KL.InfF_of_InfL
end

/- ======== 44   KLSparse ======== -/

/-!
# Sparse degrees and exponential separation

A failed L comparison forces a reversed coefficient comparison, by an
exponential factor, at every sufficiently large degree k, for some
truncation r between 1 and k. In particular it suffices to test any
unbounded subsequence of degrees. The cutoff r can be chosen uniformly
over all upper vectors passing a single upper bound on their kernel.
-/

noncomputable section
namespace KL
open List Real

variable {x y : List ℝ} {t z : ℝ}

lemma capped_gap (hx : NN x) (ht : 0 < t) (hz : 0 ≤ z) (hgap : z < Psi x t) :
    ∃ s : ℝ, 0 < s ∧ s ≤ t ∧ z < Psi x s ∧ ∃ u ∈ x, s ≤ u := by
  have hs := (hz.trans_lt hgap).trans_le (Psi_sumBound x ht)
  have hpos : ∃ u ∈ x, 0 < u := by
    by_contra! hn
    exact hs.ne' (List.sum_eq_zero fun u hu => le_antisymm (hn u hu) (hx u hu))
  obtain ⟨a,ha,ha0,hmax⟩ := peak (fun u => 0 < u) hpos
  rcases le_total t a with hta|hat
  · exact ⟨t,ht,le_rfl,hgap,a,ha,hta⟩
  have hb : ∀ u ∈ x, u ≤ a := by
    intro u hu
    rcases le_or_gt u 0 with hu'|hu'
    · exact hu'.trans ha0.le
    exact hmax u hu hu'
  refine ⟨a,ha0,hat,?_,a,ha,le_rfl⟩
  rw [Psi_eq_sum hb]
  exact hgap.trans_le (Psi_sumBound x ht)

lemma modalDegree_le (r : ℕ) (x : List ℝ) (t : ℝ) : modalDegree r x t ≤ x.length * r := by
  have h := (x.map (fun u => mode r (u/t))).sum_le_card_nsmul r (by
    intro j hj
    obtain ⟨u,_,rfl⟩ := mem_map.mp hj
    exact mode_le _ _)
  simpa [modalDegree] using h

lemma hit_degree (ht : 0 < t) (hlarge : ∃ u ∈ x, t ≤ u) {k : ℕ} (hk : 1 ≤ k) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧ k ≤ x.length*r ∧
      modalDegree (r-1) x t ≤ k ∧ k ≤ modalDegree r x t := by
  classical
  obtain ⟨u,hu,hut⟩ := hlarge
  have hk' : k ≤ modalDegree k x t := by
    have hmode : mode k (u/t) = k := by
      simp [mode,min_eq_right ((one_le_div ht).mpr hut)]
    exact hmode.ge.trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (mem_map.mpr ⟨u,hu,rfl⟩))
  have hex : ∃ r, k ≤ modalDegree r x t := ⟨k,hk'⟩
  let r := Nat.find hex
  have htop : k ≤ modalDegree r x t := Nat.find_spec hex
  have hn := htop.trans (modalDegree_le r x t)
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (by
    intro he
    rw [he,mul_zero] at hn
    omega)
  exact ⟨r,hr,Nat.find_min' hex hk',hn,
    (lt_of_not_ge (Nat.find_min hex (show r-1 < r by omega))).le,htop⟩

/-- Convert exponential separation of evaluations to separation of a
single coefficient, allowing the two cutoffs to differ. -/
lemma transfer_gap {s r k : ℕ} {c : ℝ} (hx : NN x) (hy : NN y)
    (ht : 0 < t) (hc : 0 < c) (hs : 1 ≤ s) (hsr : s ≤ r)
    (hlo : modalDegree (s-1) x t ≤ k) (hhi : k ≤ modalDegree s x t)
    (hsep : ((s:ℝ)+1)^(2*x.length) * modalCost x t *
        (exp (c*s) * (gen r y).eval ((r:ℝ)/t)) < (gen s x).eval ((s:ℝ)/t)) :
    exp (c / ((x.length:ℝ)+1) * k) * F k r y < F k r x := by
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (hs.trans hsr)
  have hp := mode_product hx ht hs hlo hhi
  have hcoeff := lt_of_mul_lt_mul_left (hsep.trans_le hp)
    (mul_nonneg (by positivity) (modalCost_pos hx ht).le)
  have hscale : c / ((x.length:ℝ)+1) * k ≤ c*s := by
    have hks' : (k:ℝ) ≤ (x.length:ℝ)*s := by
      exact_mod_cast hhi.trans (modalDegree_le s x t)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hks' hc.le, mul_nonneg hc.le
      (Nat.cast_nonneg (α := ℝ) s)]
  have hterm := coefficient_term_le_eval hy r k (div_nonneg hr.le ht.le)
  have hmul := mul_le_mul (Real.exp_le_exp.mpr hscale) hterm
    (mul_nonneg (gen_pos r hy k) (by positivity)) (exp_pos _).le
  rw [← mul_assoc] at hmul
  have hright := mul_le_mul (F_mono_r hx k hsr)
    (pow_le_pow_left₀ (by positivity : 0 ≤ (s:ℝ)/t)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsr) ht.le) k)
    (by positivity) (gen_pos r hx k)
  exact lt_of_mul_lt_mul_right ((hmul.trans_lt hcoeff).trans_le hright) (by positivity)

theorem uniform_exponential_gap (hx : NN x) (ht : 0 < t) (hz : 0 ≤ z) (hgap : z < Psi x t) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧ ∀ y : List ℝ, NN y → Psi y t ≤ z →
        exp (ε*k) * F k r y < F k r x := by
  obtain ⟨s,hs,hst,hgap',hlarge⟩ := capped_gap hx ht hz hgap
  have hcst := modalCost_pos hx hs
  obtain ⟨c,hc,R,hR⟩ := eval_separation hx hs hgap' (2*x.length) hcst
  let ε := c / ((x.length:ℝ) + 1)
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he,x.length*R+1,Nat.succ_pos _,?_⟩
  intro k hk
  obtain ⟨r,hr,hrk,hkr,hlo,hhi⟩ := hit_degree hs hlarge (show 1 ≤ k by omega)
  have hRr : R ≤ r := by
    by_contra! h
    have h' := hkr.trans (Nat.mul_le_mul_left x.length h.le)
    omega
  refine ⟨r,hr,hrk,?_⟩
  intro y hy hyt
  have hys := (Psi_mono_time y hs hst).trans hyt
  have hsep := hR r hRr hr y hy hys
  exact transfer_gap hx hy hs hc hr le_rfl hlo hhi hsep

/-- A dichotomy for finite alphabets. -/
theorem exponential_gap (hx : NN x) (hy : NN y) (hbad : ¬ L x y) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧ exp (ε*k) * F k r y < F k r x := by
  unfold L at hbad
  push_neg at hbad
  obtain ⟨t,ht,hgap⟩ := hbad
  obtain ⟨ε,he,K,hK,h⟩ := uniform_exponential_gap hx ht (Psi_nonneg hy ht) hgap
  refine ⟨ε,he,K,hK,fun k hk => ?_⟩
  obtain ⟨r,hr,hrk,h'⟩ := h k hk
  exact ⟨r,hr,hrk,h' y hy le_rfl⟩

/-- Verifying the coefficient comparison at arbitrarily large degrees
forces it at every degree, including all untested degrees. -/
theorem sparse_iff (hx : NN x) (hy : NN y) :
    FOrder x y ↔ ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∀ r : ℕ, 1 ≤ r → r ≤ k → F k r x ≤ F k r y := by
  constructor
  · exact fun h N => ⟨N,le_rfl,fun r hr _ => h r hr N⟩
  intro h
  apply FOrder_of_L hx hy
  by_contra hbad
  obtain ⟨ε,he,K,_,hsep⟩ := exponential_gap hx hy hbad
  obtain ⟨k,hk,horder⟩ := h K
  obtain ⟨r,hr,hrk,hgap⟩ := hsep k hk
  have h1 : 1 ≤ exp (ε*k) := Real.one_le_exp (by positivity)
  exact hgap.not_ge ((horder r hr hrk).trans
    (le_mul_of_one_le_left (gen_pos r hy k) h1))

theorem InfL_iff_InfF {x y : ℕ → ℝ} (hx : InfNN x) (hy : InfNN y) :
    InfL x y ↔ InfF x y := ⟨InfF_of_InfL hx hy,InfL_of_InfF hx hy⟩




/-- The sparse-degree characterization for nonnegative sequences. -/
theorem inf_sparse_iff {x y : ℕ → ℝ} (hx : InfNN x) (hy : InfNN y) :
    InfF x y ↔ ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∀ r : ℕ, 1 ≤ r → r ≤ k →
      ∀ z : ℝ, (∀ m, F k r (pref y m) ≤ z) → ∀ n, F k r (pref x n) ≤ z := by
  constructor
  · exact fun h N => ⟨N,le_rfl,fun r hr _ => h r hr N⟩
  intro h
  apply InfF_of_InfL hx hy
  intro t ht z hz n
  by_contra! hgap
  have hz0 := (Psi_nonneg (nn_pref hy 0) ht).trans (hz 0)
  obtain ⟨ε,he,K,hK,hsep⟩ := uniform_exponential_gap (nn_pref hx n) ht hz0 hgap
  obtain ⟨k,hk,horder⟩ := h K
  obtain ⟨r,hr,hrk,hsep'⟩ := hsep k hk
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (hK.trans hk)
  have h1 : 1 < exp (ε*k) := by
    simpa only [exp_zero] using Real.exp_lt_exp.mpr (mul_pos he hp)
  have hmul (m : ℕ) := hsep' _ (nn_pref hy m) (hz m)
  have hu : ∀ m, F k r (pref y m) ≤ F k r (pref x n) / exp (ε*k) := by
    intro m
    exact (le_div_iff₀ (exp_pos _)).mpr ((mul_comm _ _).le.trans (hmul m).le)
  have hlt : 0 < F k r (pref x n) := (mul_nonneg (exp_pos _).le
    (gen_pos r (nn_pref hy 0) k)).trans_lt (hmul 0)
  exact (div_lt_self hlt h1).not_ge (horder r hr hrk _ hu n)

end KL

#print axioms KL.InfL_iff_InfF
#print axioms KL.exponential_gap
#print axioms KL.sparse_iff
#print axioms KL.inf_sparse_iff
end

/- ======== 45   KLWindow ======== -/

/-!
# Uniform reversal on an open interval of ratios k/r

A single strict gap in a threshold inequality forces an exponential
factor in the opposite direction throughout an open window of slopes.
The upper vectors can even vary throughout a whole sublevel set.
-/

noncomputable section
namespace KL
open List Real

theorem uniform_window {x : List ℝ} {t z : ℝ}
    (hx : NN x) (ht : 0 < t) (hz : 0 ≤ z) (hgap : z < Psi x t) :
    ∃ a b ε : ℝ, 0 < a ∧ a < b ∧ b ≤ (x.length:ℝ) ∧ 0 < ε ∧
      ∃ R : ℕ, 1 ≤ R ∧ ∀ k r : ℕ, R ≤ r → a * r < (k:ℝ) → (k:ℝ) < b * r →
        ∀ y : List ℝ, NN y → Psi y t ≤ z → exp (ε*k) * F k r y < F k r x := by
  obtain ⟨z',hzz,hzx⟩ := exists_between hgap
  obtain ⟨c,hc,S,hS⟩ := separation_cross hx ht hzx (2*x.length) (modalCost_pos hx ht)
  have hpos : ∃ u ∈ x, 0 < u := by
    by_contra! hn
    have hn' := List.sum_eq_zero (l := x) (fun u hu => le_antisymm (hn u hu) (hx u hu))
    exact (hz.trans_lt (hgap.trans_le (Psi_sumBound x ht))).ne' hn'
  obtain ⟨a,b,ha,hab,hb,h⟩ := slope_window hx ht hpos hz hzz
  obtain ⟨R,hR⟩ := h S
  refine ⟨a,b,c / ((x.length:ℝ)+1),ha,hab,hb,by positivity,R+1,Nat.succ_pos _,?_⟩
  intro k r hr hka hkb y hy hyt
  obtain ⟨s,hs,hsp,hsr,hscale,hlo,hhi⟩ := hR k r (Nat.le_of_lt hr) hka hkb
  exact transfer_gap hx hy ht hc hsp hsr hlo hhi
    (hS s hs hsp r (hsp.trans hsr) y hy
      ((mul_le_mul_of_nonneg_left hyt (Nat.cast_nonneg _)).trans hscale))

theorem window_of_not_L {x y : List ℝ} (hx : NN x) (hy : NN y) (hbad : ¬ L x y) :
    ∃ a b ε : ℝ, 0 < a ∧ a < b ∧ b ≤ (x.length:ℝ) ∧ 0 < ε ∧
      ∃ R : ℕ, 1 ≤ R ∧ ∀ k r : ℕ, R ≤ r → a * r < (k:ℝ) → (k:ℝ) < b * r →
        exp (ε*k) * F k r y < F k r x := by
  unfold L at hbad
  push_neg at hbad
  obtain ⟨t,ht,hgap⟩ := hbad
  obtain ⟨a,b,ε,ha,hab,hb,he,R,hR,h⟩ := uniform_window hx ht (Psi_nonneg hy ht) hgap
  exact ⟨a,b,ε,ha,hab,hb,he,R,hR,fun k r hr hka hkb => h k r hr hka hkb y hy le_rfl⟩

end KL

#print axioms KL.uniform_window
#print axioms KL.window_of_not_L
end

/- ======== 46   KLSampling ======== -/

/-!
# A sampling schedule with one degree per truncation order

Each rational open interval is targeted at arbitrarily large cutoffs.
At every step we require both new indices to exceed all previous indices.
Consequently we can interchange the two indices of every chosen pair and
fix all unused indices. This gives an involution of the natural numbers.
-/

noncomputable section
namespace KL

def DenseSlopes (D : ℕ → ℕ → Prop) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∀ R : ℕ, ∃ k r : ℕ,
    R ≤ r ∧ a * r < (k : ℝ) ∧ (k : ℝ) < b * r ∧ D k r

private lemma hit_interval {S : ℕ → Prop} (hs : ∀ N : ℕ, ∃ r ≥ N, S r)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (R N : ℕ) :
    ∃ p : ℕ × ℕ, N < p.1 ∧ N < p.2 ∧ R ≤ p.2 ∧
      a * p.2 < (p.1 : ℝ) ∧ (p.1 : ℝ) < b * p.2 ∧ S p.2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((N : ℝ) / a)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (b-a))
  obtain ⟨r, hr, hsr⟩ := hs (max (N+1) (max R (max m n)))
  have hm' : (N : ℝ) / a < r :=
    hm.trans_le (Nat.cast_le.mpr (show m ≤ r by omega))
  have hn' : (1 : ℝ) / (b-a) < r :=
    hn.trans_le (Nat.cast_le.mpr (show n ≤ r by omega))
  have hm'' := (div_lt_iff₀ ha).mp hm'
  have hn'' := (div_lt_iff₀ (sub_pos.mpr hab)).mp hn'
  let k := ⌊a * r⌋₊ + 1
  have hk : a * r < (k : ℝ) := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hk' : (k : ℝ) ≤ a * r + 1 := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    exact add_le_add_right (Nat.floor_le (mul_nonneg ha.le (Nat.cast_nonneg _))) _
  have hNk : N < k := Nat.cast_lt (α := ℝ) |>.mp (by linarith only [hk, hm''])
  exact ⟨(k,r), hNk, by dsimp; omega, by dsimp; omega, hk,
    by dsimp; linarith only [hk', hn''], hsr⟩

private lemma swap_pairs (p : ℕ → ℕ × ℕ)
    (hstep : ∀ i, max (p i).1 (p i).2 < min (p (i+1)).1 (p (i+1)).2) :
    ∃ f : ℕ → ℕ, Function.Involutive f ∧ ∀ i, f (p i).2 = (p i).1 := by
  classical
  have hmono : StrictMono (fun i => max (p i).1 (p i).2) := by
    refine strictMono_nat_of_lt_succ (fun i => ?_)
    exact (hstep i).trans_le min_le_max
  have hsep {i j : ℕ} (h : i < j) : max (p i).1 (p i).2 < min (p j).1 (p j).2 := by
    cases j with
    | zero => omega
    | succ j => exact lt_of_le_of_lt (hmono.monotone (Nat.le_of_lt_succ h)) (hstep j)
  let occurs := fun u i : ℕ => u = (p i).1 ∨ u = (p i).2
  have huniq {u i j : ℕ} (hi : occurs u i) (hj : occurs u j) : i = j := by
    unfold occurs at hi hj
    rcases lt_trichotomy i j with h | h | h
    · have := hsep h
      omega
    · exact h
    · have := hsep h
      omega
  let f := fun u : ℕ => if h : ∃ i, occurs u i then
    (p h.choose).1 + (p h.choose).2 - u else u
  have hswap (i : ℕ) : f (p i).1 = (p i).2 ∧ f (p i).2 = (p i).1 := by
    have h1 : ∃ j, occurs (p i).1 j := ⟨i, Or.inl rfl⟩
    have h2 : ∃ j, occurs (p i).2 j := ⟨i, Or.inr rfl⟩
    have he1 : h1.choose = i := huniq h1.choose_spec (Or.inl rfl)
    have he2 : h2.choose = i := huniq h2.choose_spec (Or.inr rfl)
    unfold f
    rw [dif_pos h1, dif_pos h2, he1, he2]
    omega
  refine ⟨f, ?_, fun i => (hswap i).2⟩
  intro u
  by_cases hu : ∃ i, occurs u i
  · obtain ⟨i, h | h⟩ := hu
    · rw [h, (hswap i).1, (hswap i).2]
    · rw [h, (hswap i).2, (hswap i).1]
  · have hf : f u = u := dif_neg hu
    rw [hf, hf]

private abbrev Target :=
  {p : ℚ × ℚ × ℕ // 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < (p.2.1 : ℝ)}

/-- Even an involution of the degrees suffices, so no degree has to be
sampled twice, regardless of the unbounded set of allowed cutoffs. -/
theorem exists_involutive_schedule (S : ℕ → Prop) (hs : ∀ N : ℕ, ∃ r ≥ N, S r) :
    ∃ f : ℕ → ℕ, Function.Involutive f ∧ DenseSlopes (fun k r => S r ∧ k = f r) := by
  classical
  letI : Nonempty Target := ⟨⟨(1,2,0), by norm_num⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Target
  have pick (i N : ℕ) := hit_interval hs _ _ (e i).property.1 (e i).property.2
    (e i).val.2.2 N
  choose g hg using pick
  let p : ℕ → ℕ × ℕ := Nat.rec (motive := fun _ => ℕ × ℕ) (g 0 0)
    (fun i z => g (i+1) (max z.1 z.2))
  have hstep (i : ℕ) : max (p i).1 (p i).2 < min (p (i+1)).1 (p (i+1)).2 := by
    have h := hg (i+1) (max (p i).1 (p i).2)
    exact lt_min h.1 h.2.1
  have htarget (i : ℕ) :
      (e i).val.2.2 ≤ (p i).2 ∧
      ((e i).val.1 : ℝ) * (p i).2 < ((p i).1 : ℝ) ∧
      ((p i).1 : ℝ) < ((e i).val.2.1 : ℝ) * (p i).2 ∧ S (p i).2 := by
    cases i with
    | zero => exact (hg 0 0).2.2
    | succ i => exact (hg (i+1) (max (p i).1 (p i).2)).2.2
  obtain ⟨f, hf, hfp⟩ := swap_pairs p hstep
  refine ⟨f, hf, fun a b ha hab R => ?_⟩
  obtain ⟨u, hau, hub⟩ := exists_rat_btwn hab
  obtain ⟨v, huv, hvb⟩ := exists_rat_btwn hub
  obtain ⟨i, hi⟩ := he ⟨(u,v,R), ha.trans hau, huv⟩
  have h := htarget i
  rw [hi] at h
  have hr : 0 ≤ ((p i).2 : ℝ) := Nat.cast_nonneg _
  exact ⟨(p i).1, (p i).2, h.1,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hau.le hr) h.2.1,
    h.2.2.1.trans_le (mul_le_mul_of_nonneg_right hvb.le hr), h.2.2.2, (hfp i).symm⟩

theorem exists_schedule (S : ℕ → Prop) (hs : ∀ N : ℕ, ∃ r ≥ N, S r) :
    ∃ f : ℕ → ℕ, DenseSlopes (fun k r => S r ∧ k = f r) := by
  obtain ⟨f, _, hf⟩ := exists_involutive_schedule S hs
  exact ⟨f, hf⟩

end KL

#print axioms KL.exists_involutive_schedule
#print axioms KL.exists_schedule
end

/- ======== 47   KLUniversal ======== -/

/-!
# Universal sparse sampling

The same sampling schedule works in every dimension and for every
input. The coefficient inequalities may have a subexponential loss,
and removing an arbitrary finite initial segment does not matter.
-/

noncomputable section
namespace KL
open Real

variable {D : ℕ → ℕ → Prop}

theorem robust_sampling (hd : DenseSlopes D) {x y : List ℝ} (hx : NN x) (hy : NN y) :
    L x y ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k r : ℕ, N ≤ r → D k r →
      F k r x ≤ exp (ε*k) * F k r y := by
  constructor
  · intro h ε he
    refine ⟨1,fun k r hr _ => ?_⟩
    exact (FOrder_of_L hx hy h r hr k).trans
      (le_mul_of_one_le_left (gen_pos r hy k) (Real.one_le_exp (by positivity)))
  intro h
  by_contra hn
  obtain ⟨a,b,ε,ha,hab,_,he,R,_,hgap⟩ := window_of_not_L hx hy hn
  obtain ⟨N,hN⟩ := h ε he
  obtain ⟨k,r,hr,hka,hkb,hD⟩ := hd a b ha hab (max N R)
  exact (hgap k r ((le_max_right _ _).trans hr) hka hkb).not_ge
    (hN k r ((le_max_left _ _).trans hr) hD)

theorem sample_iff (hd : DenseSlopes D) {x y : List ℝ} (hx : NN x) (hy : NN y) :
    FOrder x y ↔ ∀ k r : ℕ, 1 ≤ r → D k r → F k r x ≤ F k r y := by
  constructor
  · exact fun h k r hr _ => h r hr k
  intro h
  apply FOrder_of_L hx hy
  apply (robust_sampling hd hx hy).mpr
  intro ε he
  exact ⟨1,fun k r hr hD => (h k r hr hD).trans
    (le_mul_of_one_le_left (gen_pos r hy k) (Real.one_le_exp (by positivity)))⟩

theorem inf_sample_iff (hd : DenseSlopes D) {x y : ℕ → ℝ} (hx : InfNN x) (hy : InfNN y) :
    InfF x y ↔ ∀ k r : ℕ, 1 ≤ r → D k r →
      ∀ z : ℝ, (∀ m, F k r (pref y m) ≤ z) → ∀ n, F k r (pref x n) ≤ z := by
  constructor
  · exact fun h k r hr _ => h r hr k
  intro h
  apply InfF_of_InfL hx hy
  intro t ht z hz n
  by_contra! hgap
  have hz0 := (Psi_nonneg (nn_pref hy 0) ht).trans (hz 0)
  obtain ⟨a,b,ε,ha,hab,_,he,R,hR,hsep⟩ := uniform_window (nn_pref hx n) ht hz0 hgap
  obtain ⟨k,r,hr,hka,hkb,hD⟩ := hd a b ha hab R
  have hp : 0 < (k:ℝ) := (mul_pos ha (Nat.cast_pos.mpr (hR.trans hr))).trans hka
  have h1 : 1 < exp (ε*k) := by
    simpa only [exp_zero] using Real.exp_lt_exp.mpr (mul_pos he hp)
  have hmul (m : ℕ) := hsep k r hr hka hkb _ (nn_pref hy m) (hz m)
  have hu : ∀ m, F k r (pref y m) ≤ F k r (pref x n) / exp (ε*k) := by
    intro m
    exact (le_div_iff₀ (exp_pos _)).mpr ((mul_comm _ _).le.trans (hmul m).le)
  have hlt : 0 < F k r (pref x n) := (mul_nonneg (exp_pos _).le
    (gen_pos r (nn_pref hy 0) k)).trans_lt (hmul 0)
  exact (div_lt_self hlt h1).not_ge (h k r (hR.trans hr) hD _ hu n)

/-- For every unbounded set S of cutoffs, it suffices to inspect only
one coefficient for each positive r in S. The degrees are distinct.
The order of quantifiers is important. The schedule is independent of
the lists and even of their lengths. -/
theorem one_coefficient_per_cutoff (S : ℕ → Prop) (hs : ∀ N : ℕ, ∃ r ≥ N, S r) :
    ∃ f : ℕ → ℕ, Function.Involutive f ∧
      (∀ x y : List ℝ, NN x → NN y →
        (L x y ↔ ∀ r : ℕ, 1 ≤ r → S r → F (f r) r x ≤ F (f r) r y)) ∧
      (∀ x y : ℕ → ℝ, InfNN x → InfNN y →
        (InfL x y ↔ ∀ r : ℕ, 1 ≤ r → S r →
          ∀ z : ℝ, (∀ m, F (f r) r (pref y m) ≤ z) → ∀ n, F (f r) r (pref x n) ≤ z)) := by
  obtain ⟨f,hi,hd⟩ := exists_involutive_schedule S hs
  refine ⟨f,hi,?_,?_⟩
  · intro x y hx hy
    rw [L_iff_FOrder hx hy, sample_iff hd hx hy]
    exact ⟨fun h r hr hs => h (f r) r hr ⟨hs,rfl⟩,by
      rintro h _ r hr ⟨hs,rfl⟩
      exact h r hr hs⟩
  · intro x y hx hy
    rw [InfL_iff_InfF hx hy,inf_sample_iff hd hx hy]
    exact ⟨fun h r hr hs => h (f r) r hr ⟨hs,rfl⟩,by
      rintro h _ r hr ⟨hs,rfl⟩
      exact h r hr hs⟩

end KL

#print axioms KL.robust_sampling
#print axioms KL.sample_iff
#print axioms KL.inf_sample_iff
#print axioms KL.one_coefficient_per_cutoff
end

/- ======== 48   KLOccupancy ======== -/

/-!
# The distribution of the maximum occupancy

A word records the successive boxes chosen by labelled balls. We first
allow a separate capacity for every box. Splitting off the first letter
lowers the corresponding capacity by one. Formal differentiation of the
product of truncated exponentials satisfies the same recursion.
-/

noncomputable section
namespace KL
open Polynomial

variable {n k : ℕ}

/-- Number of occurrences of letter i in a word of length k. -/
def wordLoad (w : Fin k → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun a => w a = i)).card

/-- Total product weight of the words obeying all capacities. -/
def boundedWords (x : Fin n → ℝ) (c : Fin n → ℕ) (k : ℕ) : ℝ :=
  ∑ w : Fin k → Fin n, if ∀ i, wordLoad w i ≤ c i then ∏ a, x (w a) else 0

/-- If x is a probability vector, this is the probability that no box
receives more than r balls in k independent trials. -/
def occupancy (x : Fin n → ℝ) (k r : ℕ) : ℝ := boundedWords x (fun _ => r) k

private def lowerCap (c : Fin n → ℕ) (i j : Fin n) : ℕ :=
  if i = j then c j - 1 else c j

private lemma wordLoad_cons (i j : Fin n) (w : Fin k → Fin n) :
    wordLoad (Fin.cons i w : Fin (k+1) → Fin n) j =
      (if i = j then 1 else 0) + wordLoad w j := by
  simp only [wordLoad, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private lemma fits_cons (c : Fin n → ℕ) (i : Fin n) (w : Fin k → Fin n) :
    (∀ j, wordLoad (Fin.cons i w : Fin (k+1) → Fin n) j ≤ c j) ↔
      0 < c i ∧ ∀ j, wordLoad w j ≤ lowerCap c i j := by
  simp only [wordLoad_cons, lowerCap]
  constructor
  · intro h
    have hi := h i
    rw [if_pos rfl] at hi
    refine ⟨by omega, fun j => ?_⟩
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      omega
    · simpa [hij] using h j
  · rintro ⟨hi,h⟩ j
    specialize h j
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl] at h ⊢
      omega
    · simpa [hij] using h

private lemma boundedWords_succ (x : Fin n → ℝ) (c : Fin n → ℕ) (k : ℕ) :
    boundedWords x c (k+1) = ∑ i, if 0 < c i then
      x i * boundedWords x (lowerCap c i) k else 0 := by
  unfold boundedWords
  rw [← Equiv.sum_comp (Fin.consEquiv (n := k) (fun _ => Fin n)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change (∑ w : Fin k → Fin n,
    if ∀ j, wordLoad (Fin.cons i w : Fin (k+1) → Fin n) j ≤ c j
    then ∏ a, x ((Fin.cons i w : Fin (k+1) → Fin n) a) else 0) = _
  by_cases hi : 0 < c i
  · rw [if_pos hi, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    simp only [fits_cons, hi, true_and, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      mul_ite, mul_zero]
  · simp [fits_cons, hi]

private def capGen (x : Fin n → ℝ) (c : Fin n → ℕ) : ℝ[X] :=
  ∏ i, P (c i) (x i)

private lemma derivative_P_cap (u : ℝ) (r : ℕ) :
    derivative (P r u) = if 0 < r then C u * P (r-1) u else 0 := by
  ext j
  rw [coeff_derivative, coeff_P]
  by_cases hr : 0 < r
  · rw [if_pos hr, coeff_C_mul, coeff_P]
    by_cases hj : j+1 ≤ r
    · rw [if_pos hj, if_pos (show j ≤ r-1 by omega), Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      have hp : 0 < (j:ℝ) + 1 := by positivity
      field_simp
    · rw [if_neg hj, if_neg (show ¬ j ≤ r-1 by omega)]
      ring
  · rw [if_neg hr, if_neg (show ¬ j+1 ≤ r by omega)]
    simp

private lemma capGen_lower (x : Fin n → ℝ) (c : Fin n → ℕ) (i : Fin n) :
    capGen x (lowerCap c i) =
      P (c i-1) (x i) * ∏ j ∈ Finset.univ.erase i, P (c j) (x j) := by
  rw [capGen, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [lowerCap]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [lowerCap, if_neg (Finset.mem_erase.mp hj).1.symm]

private lemma derivative_capGen (x : Fin n → ℝ) (c : Fin n → ℕ) :
    derivative (capGen x c) =
      ∑ i, if 0 < c i then C (x i) * capGen x (lowerCap c i) else 0 := by
  have h : derivative (capGen x c) =
      ∑ i, (∏ j ∈ Finset.univ.erase i, P (c j) (x j)) * derivative (P (c i) (x i)) :=
    Polynomial.derivative_prod (s := (Finset.univ : Finset (Fin n)).val)
      (f := fun i => P (c i) (x i))
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_P_cap, capGen_lower]
  split <;> ring

/-- The labelled-word generating function, with arbitrary capacities.
This identity is polynomial in the weights and needs no sign condition. -/
theorem boundedWords_eq (x : Fin n → ℝ) (c : Fin n → ℕ) (k : ℕ) :
    boundedWords x c k = (k.factorial:ℝ) * (∏ i, P (c i) (x i)).coeff k := by
  change boundedWords x c k = (k.factorial:ℝ) * (capGen x c).coeff k
  induction k generalizing c with
  | zero =>
    have hp (r : ℕ) (u : ℝ) : (P r u).eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, coeff_P]
      simp
    rw [capGen, coeff_zero_eq_eval_zero, eval_prod]
    simp [boundedWords, wordLoad, hp]
  | succ k ih =>
    have step : ((k+1).factorial : ℝ) * (capGen x c).coeff (k+1) =
        (k.factorial:ℝ) * (derivative (capGen x c)).coeff k := by
      rw [coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [boundedWords_succ, step, derivative_capGen, finset_sum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 0 < c i
    · rw [if_pos hi, if_pos hi, coeff_C_mul, ih]
      ring
    · simp [hi]

/-- Largest number of occurrences of any letter, with value zero on the
empty word over the empty alphabet. -/
def maxLoad (w : Fin k → Fin n) : ℕ := Finset.univ.sup (wordLoad w)

theorem maxLoad_le_iff (w : Fin k → Fin n) (r : ℕ) :
    maxLoad w ≤ r ↔ ∀ i, wordLoad w i ≤ r := by
  simp only [maxLoad, Finset.sup_le_iff, Finset.mem_univ, forall_const]

theorem occupancy_cdf (x : Fin n → ℝ) (k r : ℕ) :
    occupancy x k r =
      ∑ w : Fin k → Fin n with maxLoad w ≤ r, ∏ a, x (w a) := by
  simp only [occupancy, boundedWords, Finset.sum_filter, maxLoad_le_iff]

lemma word_weights_sum (x : Fin n → ℝ) (hs : ∑ i, x i = 1) (k : ℕ) :
    (∑ w : Fin k → Fin n, ∏ a, x (w a)) = 1 := by
  rw [← Fintype.sum_pow, hs, one_pow]

lemma occupancy_range (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) (k r : ℕ) :
    0 ≤ occupancy x k r ∧ occupancy x k r ≤ 1 := by
  have hw (w : Fin k → Fin n) : 0 ≤ ∏ a, x (w a) :=
    Finset.prod_nonneg (fun a _ => hx _)
  rw [occupancy_cdf]
  refine ⟨Finset.sum_nonneg (fun w _ => hw w), ?_⟩
  rw [← word_weights_sum x hs k]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun w _ _ => hw w)

theorem occupancy_eq (x : Fin n → ℝ) (k r : ℕ) :
    occupancy x k r = (k.factorial:ℝ) * F k r (List.ofFn x) := by
  rw [occupancy, boundedWords_eq, F, gen, List.map_ofFn, List.prod_ofFn]
  rfl

theorem occupancy_le_iff (x y : Fin n → ℝ) (k r : ℕ) :
    occupancy x k r ≤ occupancy y k r ↔
      F k r (List.ofFn x) ≤ F k r (List.ofFn y) := by
  rw [occupancy_eq, occupancy_eq]
  exact mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))

lemma occupancy_zero_capacity (x : Fin n → ℝ) (k : ℕ) :
    occupancy x (k+1) 0 = 0 := by
  rw [occupancy, boundedWords_succ]
  simp

/-- Kernel order is equivalent to comparison of all maximum-load CDFs.
The theorem works for arbitrary nonnegative weights. -/
theorem klemes_occupancy (x y : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (∀ t : ℝ, 0 < t →
      (∑ i, (min (x i) t + t * max (Real.log (x i/t)) 0)) ≤
      (∑ i, (min (y i) t + t * max (Real.log (y i/t)) 0))) ↔
    (∀ k r : ℕ, occupancy x k r ≤ occupancy y k r) := by
  rw [klemes_equivalence x y hx hy]
  constructor
  · intro h k r
    cases k with
    | zero => rw [occupancy_le_iff, F_zero, F_zero]
    | succ k =>
      cases r with
      | zero => rw [occupancy_zero_capacity, occupancy_zero_capacity]
      | succ r =>
        rw [occupancy_le_iff, F_vector, F_vector]
        exact h _ _ (Nat.succ_pos _) (Nat.succ_pos _)
  · intro h k r _ _
    rw [← F_vector, ← F_vector, ← occupancy_le_iff]
    exact h _ _

/-- Explicit stochastic-order formulation in terms of words. For
probability vectors the maximum load under y is stochastically smaller. -/
theorem maxLoad_order_iff (x y : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (∀ t : ℝ, 0 < t →
      (∑ i, (min (x i) t + t * max (Real.log (x i/t)) 0)) ≤
      (∑ i, (min (y i) t + t * max (Real.log (y i/t)) 0))) ↔
    (∀ k r : ℕ,
      (∑ w : Fin k → Fin n with maxLoad w ≤ r, ∏ a, x (w a)) ≤
      (∑ w : Fin k → Fin n with maxLoad w ≤ r, ∏ a, y (w a))) := by
  simp only [klemes_occupancy x y hx hy, occupancy_cdf]

end KL

#print axioms KL.boundedWords_eq
#print axioms KL.occupancy_eq
#print axioms KL.maxLoad_order_iff
end

/- ======== 49   KLProbability ======== -/

/-!
# Maximum occupancy can be compared at sparse sample sizes

The expressions below are probabilities when the weights sum to one.
All implications actually hold for arbitrary nonnegative weights.
-/

noncomputable section
namespace KL
open List Real

variable {n : ℕ} {x y : Fin n → ℝ}

theorem occupancy_all_iff (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (∀ k r : ℕ, occupancy x k r ≤ occupancy y k r) ↔ L (ofFn x) (ofFn y) := by
  rw [← klemes_occupancy x y hx hy]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  rw [psi_vector hx ht,psi_vector hy ht]

/-- Checking stochastic order of the maximum load at arbitrary large
sample sizes suffices for stochastic order at every sample size. -/
theorem occupancy_sparse (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (∀ k r : ℕ, occupancy x k r ≤ occupancy y k r) ↔
      ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∀ r : ℕ, 1 ≤ r → r ≤ k →
        occupancy x k r ≤ occupancy y k r := by
  rw [occupancy_all_iff hx hy,L_iff_FOrder (nn_vector hx) (nn_vector hy),
    sparse_iff (nn_vector hx) (nn_vector hy)]
  simp only [occupancy_le_iff]

theorem occupancy_window (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hbad : ¬ ∀ k r : ℕ, occupancy x k r ≤ occupancy y k r) :
    ∃ a b ε : ℝ, 0 < a ∧ a < b ∧ b ≤ (n:ℝ) ∧ 0 < ε ∧
      ∃ R : ℕ, 1 ≤ R ∧ ∀ k r : ℕ, R ≤ r → a * r < (k:ℝ) → (k:ℝ) < b * r →
        exp (ε*k) * occupancy y k r < occupancy x k r := by
  rw [occupancy_all_iff hx hy] at hbad
  obtain ⟨a,b,ε,ha,hab,hb,he,R,hR,h⟩ := window_of_not_L (nn_vector hx) (nn_vector hy) hbad
  refine ⟨a,b,ε,ha,hab,by simpa using hb,he,R,hR,?_⟩
  intro k r hr hka hkb
  rw [occupancy_eq,occupancy_eq,mul_left_comm (exp _)]
  exact mul_lt_mul_of_pos_left (h k r hr hka hkb) (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- A dimension-independent involution selecting one test at each of
an arbitrary unbounded family of capacity levels. -/
theorem occupancy_schedule (S : ℕ → Prop) (hs : ∀ N : ℕ, ∃ r ≥ N, S r) :
    ∃ f : ℕ → ℕ, Function.Involutive f ∧
      ∀ n : ℕ, ∀ x y : Fin n → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
        ((∀ k r : ℕ, occupancy x k r ≤ occupancy y k r) ↔
          ∀ r : ℕ, 1 ≤ r → S r → occupancy x (f r) r ≤ occupancy y (f r) r) := by
  obtain ⟨f,hi,h,_⟩ := one_coefficient_per_cutoff S hs
  refine ⟨f,hi,fun n x y hx hy => ?_⟩
  rw [occupancy_all_iff hx hy,h _ _ (nn_vector hx) (nn_vector hy)]
  simp only [occupancy_le_iff]

end KL

#print axioms KL.occupancy_sparse
#print axioms KL.occupancy_window
#print axioms KL.occupancy_schedule
end

/- ======== 50   KLTouch ======== -/

/-!
# Comparison pairs touching at a prescribed slope
-/

noncomputable section
namespace KL

structure Touch (x y : List ℝ) (a : ℝ) : Prop where
  nn : NN x
  positive : ∀ u ∈ y, 0 < u
  nonempty : 0 < x.length
  sum_lt : x.sum < y.sum
  contact : ∃ t : ℝ, 0 < t ∧ Psi x t = Psi y t
  gap : ∀ t : ℝ, 0 < t → modalSlope y t ≠ a → Psi x t < Psi y t
  strict : ∀ k r : ℕ, 1 ≤ k → 1 ≤ r → k ≤ x.length*r → F k r x < F k r y

end KL
end

/- ======== 51   KLScale ======== -/

/-!
# Homogeneity and finite stability of strict comparisons
-/

noncomputable section
namespace KL
open Polynomial Real List Filter Topology Set

variable {x y : List ℝ} {k r : ℕ} {α : ℝ}

lemma mass_coeff (x : List ℝ) (hkr : k ≤ r) :
    (k.factorial:ℝ) * F k r x = x.sum ^ k := by
  let u := x.get
  have hfits (w : Fin k → Fin x.length) (i : Fin x.length) : wordLoad w i ≤ r := by
    refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) ?_
    simpa using hkr
  have h := occupancy_eq u k r
  have hu : ofFn u = x := ofFn_get x
  have hs : x.sum = ∑ i, u i := by rw [← List.sum_ofFn,hu]
  rw [hu] at h
  rw [← h,hs,occupancy,boundedWords, Fintype.sum_pow]
  exact Finset.sum_congr rfl fun w _ => if_pos (hfits w)

lemma mass_comparison (hx : NN x) (hy : NN y) (hk : 1 ≤ k) (hkr : k ≤ r) :
    F k r x ≤ F k r y ↔ x.sum ≤ y.sum := by
  rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < k.factorial by positivity),
    mass_coeff x hkr,mass_coeff y hkr]
  exact pow_le_pow_iff_left₀ (sum_nonneg hx) (sum_nonneg hy) (Nat.ne_of_gt hk)

lemma degree_bound (x : List ℝ) (hk : x.length*r < k) : F k r x = 0 := by
  induction x generalizing k with
  | nil =>
    have hne : k ≠ 0 := by simpa using Nat.ne_of_gt hk
    simp [F,gen,coeff_one,hne]
  | cons u x ih =>
    rw [F,gen_cons,coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have he := Finset.mem_antidiagonal.mp hij
    rw [length_cons,Nat.succ_mul] at hk
    by_cases hi : ij.1 ≤ r
    · have hh := ih (k := ij.2) (by omega)
      unfold F at hh
      rw [hh,mul_zero]
    · rw [coeff_P,if_neg hi,zero_mul]

def scale (c : ℝ) (x : List ℝ) : List ℝ := x.map (fun u => c*u)

lemma scale_nn (hx : NN x) {c : ℝ} (hc : 0 ≤ c) : NN (scale c x) := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  exact mul_nonneg hc (hx v hv)

lemma scale_F (c : ℝ) (x : List ℝ) (k r : ℕ) : F k r (scale c x) = c^k * F k r x := by
  induction x generalizing k with
  | nil =>
    cases k <;> simp [scale,F,gen,coeff_one]
  | cons u x ih =>
    change F k r ((c*u) :: scale c x) = _
    simp only [F,gen_cons,coeff_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    have hh := ih ij.2
    unfold F at hh
    rw [hh,← Finset.mem_antidiagonal.mp hij,pow_add,coeff_P,coeff_P]
    split <;> ring


lemma Touch.nnY (h : Touch x y α) : NN y := fun u hu => (h.positive u hu).le

lemma Touch.some_pos (h : Touch x y α) : ∃ u ∈ x, 0 < u := by
  obtain ⟨t,ht,he⟩ := h.contact
  have hs := (List.sum_nonneg h.nn).trans_lt h.sum_lt
  have hy : y ≠ [] := by
    rintro rfl
    simp at hs
  have hp : 0 < Psi y t := by
    apply List.sum_pos
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
      simpa [psi,ht.le] using (strictMono_psi ht) (h.positive u hu)
    · simpa using hy
  by_contra! hn
  rw [← he] at hp
  have h0 := List.sum_eq_zero (l := x) (fun u hu => le_antisymm (hn u hu) (h.nn u hu))
  exact (hp.trans_le (Psi_sumBound x ht)).ne' h0

lemma Touch.scale_fails (h : Touch x y α) {c : ℝ} (hc : 1 < c) : ¬ L (scale c x) y := by
  obtain ⟨t,ht,he⟩ := h.contact
  obtain ⟨u,hu,hpos⟩ := h.some_pos
  intro hL
  have hlt : Psi x t < Psi (scale c x) t := by
    simp only [Psi,scale,List.map_map]
    refine List.sum_lt_sum _ _ ?_ ⟨u,hu,(strictMono_psi ht) (lt_mul_of_one_lt_left hpos hc)⟩
    intro v hv
    exact (strictMono_psi ht).monotone (le_mul_of_one_le_left (h.nn v hv) hc.le)
  exact hlt.not_ge ((hL t ht).trans he.ge)

/-- A finite number of strict inequalities survives small simultaneous
dilations. The factor can be required to lie below any prescribed bound. -/
lemma Touch.small_scale (h : Touch x y α) (R : ℕ) {C : ℝ} (hC : 1 < C) :
    ∃ c : ℝ, 1 < c ∧ c ≤ C ∧ (scale c x).sum ≤ y.sum ∧
      ∀ k r : ℕ, 1 ≤ k → 1 ≤ r → r < R → k ≤ x.length*r →
        F k r (scale c x) ≤ F k r y := by
  have hle : ∀ᶠ c : ℝ in 𝓝 1, ∀ r ∈ Finset.range R, ∀ k ∈ Finset.range (x.length*r+1),
      1 ≤ k → 1 ≤ r → F k r (scale c x) ≤ F k r y := by
    refine (eventually_all_finset _).mpr (fun r _ =>
      (eventually_all_finset _).mpr (fun k hk => ?_))
    by_cases hv : 1 ≤ k ∧ 1 ≤ r
    · have hc : Continuous (fun c : ℝ => c^k * F k r x) := (continuous_id'.pow k).mul continuous_const
      have hh : (1:ℝ)^k * F k r x < F k r y := by
        simpa using h.strict k r hv.1 hv.2 (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      filter_upwards [hc.continuousAt.tendsto.eventually_lt_const hh] with c hlt
      intro _ _
      rw [scale_F]
      exact hlt.le
    · exact Eventually.of_forall (fun _ hk hr => False.elim (hv ⟨hk,hr⟩))
  have hmass : ∀ᶠ c : ℝ in 𝓝 1, c*x.sum < y.sum :=
    (continuous_id'.mul continuous_const).continuousAt.tendsto.eventually_lt_const
      (show (1:ℝ)*x.sum < y.sum by simpa using h.sum_lt)
  have hh := ((hle.and hmass).and (gt_mem_nhds hC)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 1))
  obtain ⟨c,⟨⟨hsmall,hmass⟩,hc⟩,hc1⟩ := (hh.and self_mem_nhdsWithin).exists
  refine ⟨c,hc1,le_of_lt hc,?_,fun k r hk hr hrR hkr => ?_⟩
  · have he : (scale c x).sum = c*x.sum := by
      simpa [scale] using List.sum_map_mul_left x id c
    exact he.le.trans hmass.le
  · exact hsmall r (Finset.mem_range.mpr hrR) k (Finset.mem_range.mpr (Nat.lt_succ_of_le hkr)) hk hr

end KL
#print axioms KL.Touch.small_scale
#print axioms KL.scale_F
end

/- ======== 52   KLProductSharp ======== -/

/-!
# Transfer of sharp examples to the product rank

For pairs of equal sum, after multiplying both vectors by a positive
scalar s and dividing the product increment by s², the value at zero
of the continuous extension is twice the quadratic rank increment.
-/

noncomputable section
namespace KL
open List Filter Topology Set

private def remainder : List ℝ → ℝ → ℝ :=
  List.rec (motive := fun _ : List ℝ => ℝ → ℝ) (fun _ => 0)
    (fun a x r s => a * x.sum + (1+s*a) * r s)

private lemma remainder_cons (a : ℝ) (x : List ℝ) (s : ℝ) :
    remainder (a :: x) s = a * x.sum + (1+s*a) * remainder x s := rfl

private lemma rem_cont (x : List ℝ) : Continuous (remainder x) := by
  induction x with
  | nil => exact continuous_const
  | cons a x ih =>
    change Continuous (fun s => a * x.sum + (1+s*a) * remainder x s)
    exact continuous_const.add ((continuous_const.add
      (continuous_id'.mul continuous_const)).mul ih)

private lemma rem_zero (x : List ℝ) : 2*remainder x 0 = x.sum^2 - sqSum x := by
  induction x with
  | nil => simp [sqSum,remainder]
  | cons a x ih =>
    rw [remainder_cons,sum_cons,show sqSum (a :: x) = a^2 + sqSum x from rfl]
    linarith only [ih]

private lemma rem_eq (x : List ℝ) (s : ℝ) :
    (x.map (fun a => 1+s*a)).prod = 1 + s*x.sum + s^2*remainder x s := by
  induction x with
  | nil => simp [remainder]
  | cons a x ih =>
    rw [map_cons,prod_cons,ih,remainder_cons,sum_cons]
    ring

private lemma firstRank_scale (n : ℕ) (x : Fin n → ℝ) (s : ℝ) :
    firstRank (fun i => s*x i) = 1 + s*(ofFn x).sum + s^2*remainder (ofFn x) s := by
  rw [← rem_eq]
  simp [firstRank,map_ofFn,prod_ofFn,Function.comp_def]

private lemma scaled_l {n : ℕ} {x y : Fin n → ℝ}
    (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) (hl : L (ofFn x) (ofFn y))
    {s : ℝ} (hs : 0 < s) :
    L (ofFn (fun i => s*x i)) (ofFn (fun i => s*y i)) := by
  have hxn := nn_vector (fun j => (hx j).le)
  have hyn := nn_vector (fun j => (hy j).le)
  have he (z : Fin n → ℝ) : ofFn (fun i => s*z i) = scale s (ofFn z) := by
    simp [scale,map_ofFn,Function.comp_def]
  rw [he,he]
  apply L_of_FOrder (scale_nn hxn hs.le) (scale_nn hyn hs.le)
  intro r hr k
  rw [scale_F,scale_F]
  exact mul_le_mul_of_nonneg_left (FOrder_of_L hxn hyn hl r hr k) (pow_nonneg hs.le _)

theorem product_lift_ordered {K M : ℝ} {n : ℕ} {x y : Fin n → ℝ} {i : Fin n}
    (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j)
    (hxs : Antitone x) (hys : Antitone y) (hl : L (ofFn x) (ofFn y))
    (hsum : (ofFn x).sum = (ofFn y).sum)
    (hprod : (ofFn x).prod = (ofFn y).prod)
    (hxm : ∀ j, x j ≤ M) (hym : ∀ j, y j ≤ M)
    (hbad : K*M*(quadRank M y - quadRank M x) < |x i - y i|^3) :
    ∃ (a b : Fin n → ℝ) (B : ℝ), (∀ j, 0 < a j) ∧ (∀ j, 0 < b j) ∧
      Antitone a ∧ Antitone b ∧ L (ofFn a) (ofFn b) ∧ (ofFn a).sum = (ofFn b).sum ∧
      (ofFn a).prod = (ofFn b).prod ∧
      (∀ j, a j ≤ B) ∧ (∀ j, b j ≤ B) ∧
      (x i < y i → a i < b i) ∧
      K*B*max B (1/2)*(firstRank b - firstRank a) < |a i - b i|^3 := by
  let R := fun s => remainder (ofFn y) s - remainder (ofFn x) s
  have hR : Continuous R := (rem_cont _).sub (rem_cont _)
  have hz : R 0 = 2*(quadRank M y - quadRank M x) := by
    unfold R quadRank
    rw [hsum]
    have h := rem_zero (ofFn x)
    rw [hsum] at h
    linarith only [h,rem_zero (ofFn y)]
  have hm : Continuous (fun s => K*M*max (s*M) (1/2) * R s) :=
    (continuous_const.mul ((continuous_id'.mul continuous_const).max continuous_const)).mul hR
  have h0 : K*M*max (0*M) (1/2)*R 0 < |x i - y i|^3 := by
    rw [zero_mul, max_eq_right (by norm_num : (0:ℝ) ≤ 1/2),hz]
    linarith only [hbad]
  have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), K*M*max (s*M) (1/2)*R s < |x i - y i|^3 :=
    ((hm.tendsto 0).eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hs,hlt⟩ := (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧
    K*M*max (s*M) (1/2)*R s < |x i - y i|^3 from
    Filter.Eventually.and self_mem_nhdsWithin hev).exists
  refine ⟨fun j => s*x j,fun j => s*y j,s*M,
    fun j => mul_pos hs (hx j),fun j => mul_pos hs (hy j),
    fun _ _ h => mul_le_mul_of_nonneg_left (hxs h) hs.le,
    fun _ _ h => mul_le_mul_of_nonneg_left (hys h) hs.le,
    scaled_l hx hy hl hs,?_,?_,
    fun j => mul_le_mul_of_nonneg_left (hxm j) hs.le,
    fun j => mul_le_mul_of_nonneg_left (hym j) hs.le,
    fun h => mul_lt_mul_of_pos_left h hs,?_⟩
  · simp only [sum_ofFn] at hsum ⊢
    rw [← Finset.mul_sum,← Finset.mul_sum,hsum]
  · simp only [prod_ofFn] at hprod ⊢
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,hprod]
  · have he : firstRank (fun j => s*y j) - firstRank (fun j => s*x j) = s^2*R s := by
      rw [firstRank_scale,firstRank_scale,hsum]
      unfold R
      ring
    rw [he,← mul_sub,abs_mul,abs_of_pos hs,mul_pow]
    apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left hlt (pow_pos hs 3))
    ring

theorem product_lift {K M : ℝ} {n : ℕ} {x y : Fin n → ℝ} {i : Fin n}
    (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j)
    (hxs : Antitone x) (hys : Antitone y) (hl : L (ofFn x) (ofFn y))
    (hsum : (ofFn x).sum = (ofFn y).sum)
    (hprod : (ofFn x).prod = (ofFn y).prod)
    (hxm : ∀ j, x j ≤ M) (hym : ∀ j, y j ≤ M)
    (hbad : K*M*(quadRank M y - quadRank M x) < |x i - y i|^3) :
    ∃ (a b : Fin n → ℝ) (B : ℝ), (∀ j, 0 < a j) ∧ (∀ j, 0 < b j) ∧
      Antitone a ∧ Antitone b ∧ L (ofFn a) (ofFn b) ∧ (ofFn a).sum = (ofFn b).sum ∧
      (ofFn a).prod = (ofFn b).prod ∧
      (∀ j, a j ≤ B) ∧ (∀ j, b j ≤ B) ∧
      K*B*max B (1/2)*(firstRank b - firstRank a) < |a i - b i|^3 := by
  obtain ⟨a,b,B,ha,hb,has,hbs,hab,he,hp,ham,hbm,_,h⟩ :=
    product_lift_ordered hx hy hxs hys hl hsum hprod hxm hym hbad
  exact ⟨a,b,B,ha,hb,has,hbs,hab,he,hp,ham,hbm,h⟩

end KL
#print axioms KL.product_lift
end

/- ======== 53   KLOptimalProduct ======== -/

/-!
# The sharp constant for the product rank

Even on equal-sum vectors, the constant in the product estimate cannot be
lowered uniformly in the dimension and the size of the upper bound.
-/

noncomputable section
namespace KL
open List

theorem product_counterexample (K : ℝ) (hK : K < 24) :
    ∃ (n : ℕ) (x y : Fin n → ℝ) (M : ℝ) (i : Fin n),
      (∀ j, 0 < x j) ∧ (∀ j, 0 < y j) ∧ Antitone x ∧ Antitone y ∧
      L (ofFn x) (ofFn y) ∧ (ofFn x).sum = (ofFn y).sum ∧
      (ofFn x).prod = (ofFn y).prod ∧
      (∀ j, x j ≤ M) ∧ (∀ j, y j ≤ M) ∧
      K*M*max M (1/2)*(firstRank y - firstRank x) < |x i - y i|^3 := by
  obtain ⟨n,x,y,M,i,hx,hy,hxs,hys,hl,he,hp,hxm,hym,hbad⟩ :=
    cubic_counterexample_equal_product K hK
  obtain ⟨a,b,B,h⟩ := product_lift hx hy hxs hys hl he hp hxm hym hbad
  exact ⟨n,a,b,B,i,h⟩

theorem optimal_product_constant (K : ℝ) :
    (∀ (n : ℕ) (x y : Fin n → ℝ) (M : ℝ) (i : Fin n),
      (∀ j, 0 ≤ x j) → (∀ j, 0 ≤ y j) → Antitone x → Antitone y →
      L (ofFn x) (ofFn y) → (∀ j, x j ≤ M) → (∀ j, y j ≤ M) →
      |x i - y i|^3 ≤ K*M*max M (1/2)*(firstRank y - firstRank x)) ↔ 24 ≤ K := by
  constructor
  · intro h
    by_contra! hk
    obtain ⟨n,x,y,M,i,hx,hy,hxs,hys,hl,_,_,hxm,hym,hbad⟩ := product_counterexample K hk
    exact hbad.not_ge (h n x y M i (fun j => (hx j).le) (fun j => (hy j).le)
      hxs hys hl hxm hym)
  · intro hk n x y M i hx hy hxs hys hl hxm hym
    have hM := (hx i).trans (hxm i)
    have hp : firstRank x ≤ firstRank y := by
      by_cases he : x = y
      · exact (congrArg firstRank he).le
      exact (firstRank_lt hx hy hxs hys hl he).le
    apply (cubic_firstRank_bound i hx hy hxs hys hl hxm hym).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk hM) (le_max_of_le_right (by norm_num)))
      (sub_nonneg.mpr hp)

end KL
#print axioms KL.product_counterexample
#print axioms KL.optimal_product_constant
end

/- ======== 54   KLUpChoice ======== -/

/-!
# A family approaching the sharp upward cost

There are k copies of each of a and b in the first list, with
1 < a < c < b. The second list has k+1 copies of c and k-1 ones.
The roots a,b are specified by their sum and product.
-/

noncomputable section
namespace KL.Upward
open KL.Sharp Filter Topology Set

def center (k : ℕ) (s : ℝ) : ℝ :=
  ((k:ℝ)+1)/(2*k) * ((c k s - 1)/s)

def disc (k : ℕ) (s : ℝ) : ℝ :=
  (center k s)^2 - q k s/s^2

def side (k : ℕ) (s : ℝ) : ℝ := Real.sqrt (disc k s)

def a (k : ℕ) (s : ℝ) := 1+s*(center k s - side k s)
def b (k : ℕ) (s : ℝ) := 1+s*(center k s + side k s)

def cost (k : ℕ) (s : ℝ) := ((k:ℝ)+1)/k*(c k s-1)^2 - 2*k*q k s

structure Good (k : ℕ) (s : ℝ) : Prop where
  count : 2 ≤ k
  pos : 0 < s
  disc_pos : 0 < disc k s
  lower : 1 < a k s
  gap : a k s < c k s
  upper : c k s < b k s

private lemma choose_size {K : ℝ} (hK : K < 12) :
    ∃ k : ℕ, 2 ≤ k ∧ K*((k:ℝ)*((k:ℝ)^2-1)/12) < ((k:ℝ)-1)^3 := by
  have h := tendsto_one_div_atTop_nhds_zero_nat
  have hleft := (((h.pow 2).const_sub 1).div_const 12).const_mul K
  have hright := (h.const_sub 1).pow 3
  have hev := hleft.eventually_lt hright (by norm_num; linarith)
  obtain ⟨k,hk,hlt⟩ := ((eventually_ge_atTop 2).and hev).exists
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hm := mul_lt_mul_of_pos_left hlt (pow_pos hk' 3)
  change (k:ℝ)^3 * (K*((1-(1/(k:ℝ))^2)/12)) < (k:ℝ)^3*(1-1/k)^3 at hm
  refine ⟨k,hk,lt_of_eq_of_lt ?_ (hm.trans_eq ?_)⟩ <;> field_simp

private lemma root_bounds {r : ℝ} (hr : 2 ≤ r) :
    0 < (r^2-1)/4 ∧ (r-1)/2 < Real.sqrt ((r^2-1)/4) ∧
    Real.sqrt ((r^2-1)/4) < (r+1)/2 := by
  have hp : 0 < (r^2-1)/4 := by nlinarith
  have h0 := Real.sqrt_nonneg ((r^2-1)/4)
  have hh := Real.sq_sqrt hp.le
  refine ⟨hp,?_,?_⟩
  · by_contra! h
    have hw := pow_le_pow_left₀ h0 h 2
    nlinarith only [hw,hh,hr]
  · by_contra! h
    have hw := pow_le_pow_left₀ (show 0 ≤ (r+1)/2 by linarith) h 2
    nlinarith only [hw,hh,hr]

theorem choose {K : ℝ} (hK : K < 12) :
    ∃ (k : ℕ) (s : ℝ), Good k s ∧
      K*b k s*(cost k s/4) < (c k s - a k s)^3 := by
  obtain ⟨k,hk,hkbad⟩ := choose_size hK
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  let p := ((k:ℝ)+1)/2
  let T := ((k:ℝ)^2-1)/4
  let v := Real.sqrt T
  obtain ⟨hTp,hv₁,hv₂⟩ := root_bounds hk2
  have hpos : 0 < (k:ℝ)-1 := by linarith
  have hsep : (k:ℝ)-1 < (k:ℝ)-p+v := by unfold p v T; linarith
  have hlt : (k:ℝ) < p+v := by unfold p v T; linarith
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hc := (c_asym hk1).mono_left (nhdsGT_le_nhdsNE 0)
  have hq := (q_asym hk1).mono_left (nhdsGT_le_nhdsNE 0)
  have hc₀ : Tendsto (center k) (𝓝[>] 0) (𝓝 p) := by
    have hu := hc.const_mul (((k:ℝ)+1)/(2*k))
    rw [show ((k:ℝ)+1)/(2*k)*k = p by unfold p; field_simp] at hu
    exact hu
  have hd : Tendsto (disc k) (𝓝[>] 0) (𝓝 T) := by
    have hu := (hc₀.pow 2).sub hq
    rw [show p^2-((k:ℝ)+1)/2 = T by unfold p T; ring] at hu
    exact hu
  have hv : Tendsto (side k) (𝓝[>] 0) (𝓝 v) := hd.sqrt
  have hb : Tendsto (b k) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_mul,add_zero] using (hs.mul (hc₀.add hv)).const_add 1
  have hz : Tendsto (fun s => cost k s/s^3) (𝓝[>] 0) (𝓝 ((k:ℝ)*((k:ℝ)^2-1)/3)) :=
    (upward_asymptotic hk1).mono_left (nhdsGT_le_nhdsNE 0)
  have hgl := (hc.sub hc₀).add hv
  have htest := ((hb.const_mul K).mul (hz.div_const 4)).eventually_lt
    (hgl.pow 3) (by
      rw [mul_one,show (k:ℝ)*((k:ℝ)^2-1)/3/4 = k*((k:ℝ)^2-1)/12 by ring]
      exact hkbad.trans (pow_lt_pow_left₀ hsep hpos.le (by decide)))
  have hgood : ∀ᶠ s in 𝓝[>] (0:ℝ), Good k s ∧
      K*b k s*(cost k s/4) < (c k s - a k s)^3 := by
    filter_upwards [self_mem_nhdsWithin,hd.eventually (lt_mem_nhds hTp),
      hv.eventually_lt hc₀ hv₂,hgl.eventually (lt_mem_nhds (hpos.trans hsep)),
      hc.eventually_lt (hc₀.add hv) hlt,htest] with s hsp hr hs₁ hs₂ hs₃ hbad
    have hp : 0 < s := hsp
    have hg : (c k s-1)/s - center k s + side k s = (c k s - a k s)/s := by
      unfold a
      field_simp
      ring
    have hh : 0 < (c k s - a k s)/s := hg ▸ hs₂
    refine ⟨⟨hk,hp,hr,?_,?_,?_⟩,?_⟩
    · exact lt_add_of_pos_right 1 (mul_pos hp (sub_pos.mpr hs₁))
    · have h' := (lt_div_iff₀ hp).mp hh
      rw [zero_mul] at h'
      exact sub_pos.mp h'
    · have hgt := (div_lt_iff₀ hp).mp hs₃
      unfold b
      linarith only [hgt]
    · change K*b k s*(cost k s/s^3/4) <
        ((c k s-1)/s - center k s + side k s)^3 at hbad
      rw [hg,div_pow,div_right_comm,← mul_div_assoc,
        div_lt_div_iff_of_pos_right (by positivity)] at hbad
      exact hbad
  obtain ⟨s,hs'⟩ := hgood.exists
  exact ⟨k,s,hs'⟩

end KL.Upward

#print axioms KL.Upward.choose
end

/- ======== 55   KLUpPair ======== -/

/-!
# Two equal-mass, equal-product populations with an upward discrepancy
-/

noncomputable section
namespace KL.Upward
open List KL.Sharp

variable {k : ℕ} {s : ℝ}

def X (k : ℕ) (s : ℝ) := replicate k (b k s) ++ replicate k (a k s)
def Y (k : ℕ) (s : ℝ) := replicate (k+1) (c k s) ++ replicate (k-1) (1:ℝ)

lemma Good.kpos (h : Good k s) : 1 ≤ k := Nat.le_trans (by decide) h.count
lemma Good.ap (h : Good k s) : 0 < a k s := zero_lt_one.trans h.lower
lemma Good.cp (h : Good k s) : 0 < c k s := h.ap.trans h.gap
lemma Good.bp (h : Good k s) : 0 < b k s := h.cp.trans h.upper

private lemma Good.center (h : Good k s) :
    2*s*Upward.center k s = ((k:ℝ)+1)/k*(c k s-1) := by
  have hk : (0:ℝ) < k := by exact_mod_cast h.kpos
  have hs := h.pos
  unfold Upward.center
  field_simp

lemma Good.sumRoots (h : Good k s) :
    a k s + b k s = 2+((k:ℝ)+1)/k*(c k s-1) := by
  rw [← h.center]
  unfold a b
  ring

lemma Good.prodRoots (h : Good k s) : a k s * b k s = w k s := by
  have hs := h.pos
  have hk : (0:ℝ) < k := by exact_mod_cast h.kpos
  have he : (side k s)^2 = (Upward.center k s)^2 - q k s/s^2 :=
    Real.sq_sqrt h.disc_pos.le
  calc
    _ = 1 + 2*s*Upward.center k s +
        s^2*((Upward.center k s)^2-(side k s)^2) := by unfold a b; ring
    _ = _ := by
      rw [he,sub_sub_cancel,h.center,mul_div_cancel₀ _ (pow_ne_zero _ hs.ne')]
      unfold q
      field_simp
      ring

lemma Good.sum (h : Good k s) : (X k s).sum = (Y k s).sum := by
  have hk : (0:ℝ) < k := by exact_mod_cast h.kpos
  simp only [X,Y,sum_append,sum_replicate,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub h.kpos,mul_one]
  have ht := h.sumRoots
  field_simp at ht
  linarith only [ht]

lemma Good.prod (h : Good k s) : (X k s).prod = (Y k s).prod := by
  simp only [X,Y,prod_append,prod_replicate,one_pow,mul_one]
  rw [← mul_pow,mul_comm,h.prodRoots]
  unfold c w
  rw [← pow_mul,← pow_mul,Nat.mul_comm]

lemma Good.sq (h : Good k s) : sqSum (X k s) - sqSum (Y k s) = cost k s := by
  have hk : (0:ℝ) < k := by exact_mod_cast h.kpos
  simp only [X,Y,sqSum,map_append,map_replicate,sum_append,sum_replicate,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,Nat.cast_sub h.kpos,one_pow,mul_one]
  rw [show (k:ℝ)*b k s^2 + (k:ℝ)*a k s^2 =
      (k:ℝ)*((a k s + b k s)^2-2*(a k s*b k s)) by ring,
      h.sumRoots,h.prodRoots]
  unfold cost q
  field_simp
  ring

private lemma Good.tangent (h : Good k s) (t : ℝ) :
    (k:ℝ)*Sharp.tangent t (b k s) + (k:ℝ)*Sharp.tangent t (a k s) =
    ((k:ℝ)+1)*Sharp.tangent t (c k s) + ((k:ℝ)-1)*Sharp.tangent t 1 := by
  have hlog := congrArg Real.log h.prod
  simp only [X,Y,prod_append,prod_replicate,one_pow,mul_one,
    Real.log_mul (pow_pos h.bp k).ne' (pow_pos h.ap k).ne',
    Real.log_pow,Nat.cast_add,Nat.cast_one] at hlog
  simp only [Sharp.tangent,Real.log_one]
  linear_combination t*hlog

lemma Good.order (h : Good k s) : L (X k s) (Y k s) := by
  have hx : NN (X k s) := nn_append.mpr ⟨NN.repl h.bp.le _,NN.repl h.ap.le _⟩
  have hy : NN (Y k s) := nn_append.mpr ⟨NN.repl h.cp.le _,NN.repl zero_le_one _⟩
  have hmax : ∀ u ∈ Y k s, u ≤ c k s := by
    intro u hu
    rcases mem_append.mp hu with hu|hu
    · exact (mem_replicate.mp hu).2.le
    exact (mem_replicate.mp hu).2.le.trans (h.lower.trans h.gap).le
  apply barrier hx hy h.ap.le hmax h.sum.le
  · intro t ht hta
    have htb := hta.trans (h.gap.trans h.upper).le
    simp only [X,Y,psi_append,psi_repl,Nat.cast_add,Nat.cast_one,Nat.cast_sub h.kpos,
      psi_log ht hta,psi_log ht htb]
    change (k:ℝ)*Sharp.tangent t (b k s) + (k:ℝ)*Sharp.tangent t (a k s) ≤ _
    rw [h.tangent t]
    have hn : (0:ℝ) ≤ k-1 := sub_nonneg.mpr (by exact_mod_cast h.kpos)
    exact add_le_add (mul_le_mul_of_nonneg_left (tangent_le h.cp ht) (by positivity))
      (mul_le_mul_of_nonneg_left (tangent_le zero_lt_one ht) hn)
  · have he : ((X k s).filter (fun u => decide (a k s < u ∧ u < c k s))) = [] := by
      apply filter_eq_nil_iff.mpr
      intro u hu hv
      obtain ⟨h₁,h₂⟩ := of_decide_eq_true hv
      rcases mem_append.mp hu with hu|hu
      · exact h₂.not_ge (h.upper.le.trans (mem_replicate.mp hu).2.ge)
      exact h₁.not_ge (mem_replicate.mp hu).2.le
    rw [he]
    exact Nat.zero_le _

lemma Good.vectors (h : Good k s) :
    ∃ (x y : Fin (2*k) → ℝ) (i : Fin (2*k)), ofFn x = X k s ∧ ofFn y = Y k s ∧
    (∀ j, 0 < x j) ∧ (∀ j, 0 < y j) ∧ Antitone x ∧ Antitone y ∧
    (∀ j, x j ≤ b k s) ∧ (∀ j, y j ≤ b k s) ∧ x i = a k s ∧ y i = c k s := by
  have hk := h.count
  let i : Fin (2*k) := ⟨k,by omega⟩
  obtain ⟨x,hx,hxp,hxm,hxs,hxi⟩ := row_struct (m := k) (n := k) (p := 0)
    (j := k) (by omega) le_rfl (by omega) h.ap le_rfl (h.gap.trans h.upper).le le_rfl i rfl
  obtain ⟨y,hy,hyp,hym,hys,hyi⟩ := row_struct (m := 0) (n := k+1) (p := k-1)
    (j := k) (by omega) (Nat.zero_le _) (by omega) zero_lt_one (h.lower.trans h.gap).le
      le_rfl h.upper.le i rfl
  refine ⟨x,y,i,?_,?_,hxp,hyp,hxs,hys,hxm,hym,hxi,hyi⟩
  · simpa [row,X] using hx
  · simpa [row,Y] using hy

end KL.Upward

#print axioms KL.Upward.Good.vectors
#print axioms KL.Upward.Good.order
#print axioms KL.Upward.Good.sq
end

/- ======== 56   KLUpOptimal ======== -/

/-!
# Sharp constants for each direction of a coordinate change

Both ranks have optimal coefficient 12 for upward motion and 24 for
downward motion. All counterexamples can be taken to have positive
coordinates, equal sums and equal products.
-/

noncomputable section
namespace KL
open List

theorem cubic_upward_counterexample (K : ℝ) (hK : K < 12) :
    ∃ (n : ℕ) (x y : Fin n → ℝ) (M : ℝ) (i : Fin n),
      (∀ j, 0 < x j) ∧ (∀ j, 0 < y j) ∧ Antitone x ∧ Antitone y ∧
      L (ofFn x) (ofFn y) ∧ (ofFn x).sum = (ofFn y).sum ∧
      (ofFn x).prod = (ofFn y).prod ∧
      (∀ j, x j ≤ M) ∧ (∀ j, y j ≤ M) ∧ x i < y i ∧
      K*M*(quadRank M y - quadRank M x) < (y i - x i)^3 := by
  obtain ⟨k,s,h,hgap⟩ := Upward.choose hK
  obtain ⟨x,y,i,hx,hy,hxp,hyp,hxs,hys,hxm,hym,hxi,hyi⟩ := h.vectors
  refine ⟨2*k,x,y,Upward.b k s,i,hxp,hyp,hxs,hys,
    by rw [hx,hy]; exact h.order, by rw [hx,hy]; exact h.sum,
    by rw [hx,hy]; exact h.prod,hxm,hym,by rw [hxi,hyi]; exact h.gap,?_⟩
  rw [hxi,hyi,quadRank,quadRank,hx,hy,h.sum,sub_sub_sub_cancel_left,← sub_div,h.sq]
  exact hgap

theorem product_upward_counterexample (K : ℝ) (hK : K < 12) :
    ∃ (n : ℕ) (x y : Fin n → ℝ) (M : ℝ) (i : Fin n),
      (∀ j, 0 < x j) ∧ (∀ j, 0 < y j) ∧ Antitone x ∧ Antitone y ∧
      L (ofFn x) (ofFn y) ∧ (ofFn x).sum = (ofFn y).sum ∧
      (ofFn x).prod = (ofFn y).prod ∧
      (∀ j, x j ≤ M) ∧ (∀ j, y j ≤ M) ∧ x i < y i ∧
      K*M*max M (1/2)*(firstRank y - firstRank x) < (y i - x i)^3 := by
  obtain ⟨n,x,y,M,i,hx,hy,hxs,hys,hl,he,hp,hxm,hym,hi,hbad⟩ :=
    cubic_upward_counterexample K hK
  have hh : K*M*(quadRank M y - quadRank M x) < |x i - y i|^3 := by
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hi)]
    exact hbad
  obtain ⟨a,b,B,ha,hb,has,hbs,hab,hs,hf,ham,hbm,horder,h⟩ :=
    product_lift_ordered hx hy hxs hys hl he hp hxm hym hh
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (horder hi))] at h
  exact ⟨n,a,b,B,i,ha,hb,has,hbs,hab,hs,hf,ham,hbm,horder hi,h⟩

theorem product_upward_bound {n : ℕ} {x y : Fin n → ℝ} {M : ℝ} (i : Fin n)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hxs : Antitone x) (hys : Antitone y) (hl : L (ofFn x) (ofFn y))
    (hxm : ∀ j, x j ≤ M) (hym : ∀ j, y j ≤ M) :
    (y i - x i)^3 ≤ 12*M*max M (1/2)*(firstRank y - firstRank x) := by
  have hM := (hx i).trans (hxm i)
  rw [mul_assoc (12*M)]
  exact (cubic_upward_bound i hx hy hxs hys hl hxm hym).trans
    (mul_le_mul_of_nonneg_left (quadRank_le_firstRank M hx hy hl) (by positivity))

private lemma two_directions {a b K : ℝ} (hu : (-a)^3 ≤ 12*b) (hd : a^3 ≤ K*b)
    (hb : 0 ≤ b) : |a|^3 ≤ max 12 K * b := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
    exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hb)
  · rw [abs_of_nonpos h]
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb)

theorem optimal_upward_constant (K : ℝ) :
    (∀ (n : ℕ) (x y : Fin n → ℝ) (M : ℝ) (i : Fin n),
      (∀ j, 0 ≤ x j) → (∀ j, 0 ≤ y j) → Antitone x → Antitone y →
      L (ofFn x) (ofFn y) → (∀ j, x j ≤ M) → (∀ j, y j ≤ M) →
      (y i - x i)^3 ≤ K*M*(quadRank M y - quadRank M x)) ↔ 12 ≤ K := by
  constructor
  · intro h
    by_contra! hK
    obtain ⟨n,x,y,M,i,hx,hy,hxs,hys,hl,_,_,hxm,hym,_,hbad⟩ := cubic_upward_counterexample K hK
    exact hbad.not_ge (h n x y M i (fun j => (hx j).le) (fun j => (hy j).le) hxs hys hl hxm hym)
  · intro hK n x y M i hx hy hxs hys hl hxm hym
    have hM := (hx i).trans (hxm i)
    have hp : 0 ≤ quadRank M y - quadRank M x := by
      by_cases h : x = y
      · simp [h]
      exact (sub_pos.mpr (quadRank_lt hx hy hxs hys hl hxm hym h)).le
    apply (cubic_upward_bound i hx hy hxs hys hl hxm hym).trans
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_right hK (by positivity)

theorem optimal_downward_constant (K : ℝ) :
    (∀ (n : ℕ) (x y : Fin n → ℝ) (M : ℝ) (i : Fin n),
      (∀ j, 0 ≤ x j) → (∀ j, 0 ≤ y j) → Antitone x → Antitone y →
      L (ofFn x) (ofFn y) → (∀ j, x j ≤ M) → (∀ j, y j ≤ M) →
      (x i - y i)^3 ≤ K*M*(quadRank M y - quadRank M x)) ↔ 24 ≤ K := by
  constructor
  · intro h
    suffices hge : 24 ≤ max 12 K by
      rcases le_max_iff.mp hge with hle|hle
      · norm_num at hle
      exact hle
    apply (optimal_cubic_constant (max 12 K)).mp
    intro n x y M i hx hy hxs hys hl hxm hym
    have hM := (hx i).trans (hxm i)
    have hp : 0 ≤ quadRank M y - quadRank M x := by
      by_cases h : x = y
      · simp [h]
      exact (sub_pos.mpr (quadRank_lt hx hy hxs hys hl hxm hym h)).le
    simp only [mul_assoc]
    apply two_directions
    · simpa only [neg_sub,mul_assoc] using cubic_upward_bound i hx hy hxs hys hl hxm hym
    · simpa only [mul_assoc] using h n x y M i hx hy hxs hys hl hxm hym
    positivity
  · intro hK n x y M i hx hy hxs hys hl hxm hym
    have h := (optimal_cubic_constant K).mpr hK n x y M i hx hy hxs hys hl hxm hym
    rcases le_total 0 (x i - y i) with h0|h0
    · rwa [abs_of_nonneg h0] at h
    · have hp : 0 ≤ |x i - y i|^3 := by positivity
      exact le_trans (by nlinarith only [mul_nonpos_of_nonpos_of_nonneg h0 (sq_nonneg (x i - y i)),hp]) h

theorem optimal_product_upward_constant (K : ℝ) :
    (∀ (n : ℕ) (x y : Fin n → ℝ) (M : ℝ) (i : Fin n),
      (∀ j, 0 ≤ x j) → (∀ j, 0 ≤ y j) → Antitone x → Antitone y →
      L (ofFn x) (ofFn y) → (∀ j, x j ≤ M) → (∀ j, y j ≤ M) →
      (y i - x i)^3 ≤ K*M*max M (1/2)*(firstRank y - firstRank x)) ↔ 12 ≤ K := by
  constructor
  · intro h
    by_contra! hK
    obtain ⟨n,x,y,M,i,hx,hy,hxs,hys,hl,_,_,hxm,hym,_,hbad⟩ := product_upward_counterexample K hK
    exact hbad.not_ge (h n x y M i (fun j => (hx j).le) (fun j => (hy j).le) hxs hys hl hxm hym)
  · intro hK n x y M i hx hy hxs hys hl hxm hym
    have hM := (hx i).trans (hxm i)
    have hp : 0 ≤ firstRank y - firstRank x := by
      by_cases h : x = y
      · simp [h]
      exact (sub_pos.mpr (firstRank_lt hx hy hxs hys hl h)).le
    have hhalf : 0 ≤ max M (1/2) := le_max_of_le_left hM
    apply (product_upward_bound i hx hy hxs hys hl hxm hym).trans
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_right hK (by positivity)

theorem optimal_product_downward_constant (K : ℝ) :
    (∀ (n : ℕ) (x y : Fin n → ℝ) (M : ℝ) (i : Fin n),
      (∀ j, 0 ≤ x j) → (∀ j, 0 ≤ y j) → Antitone x → Antitone y →
      L (ofFn x) (ofFn y) → (∀ j, x j ≤ M) → (∀ j, y j ≤ M) →
      (x i - y i)^3 ≤ K*M*max M (1/2)*(firstRank y - firstRank x)) ↔ 24 ≤ K := by
  constructor
  · intro h
    suffices hge : 24 ≤ max 12 K by
      rcases le_max_iff.mp hge with hle|hle
      · norm_num at hle
      exact hle
    apply (optimal_product_constant (max 12 K)).mp
    intro n x y M i hx hy hxs hys hl hxm hym
    have hM := (hx i).trans (hxm i)
    have hp : 0 ≤ firstRank y - firstRank x := by
      by_cases h : x = y
      · simp [h]
      exact (sub_pos.mpr (firstRank_lt hx hy hxs hys hl h)).le
    have hhalf : 0 ≤ max M (1/2) := le_max_of_le_left hM
    simp only [mul_assoc]
    apply two_directions
    · simpa only [neg_sub,mul_assoc] using product_upward_bound i hx hy hxs hys hl hxm hym
    · simpa only [mul_assoc] using h n x y M i hx hy hxs hys hl hxm hym
    positivity
  · intro hK n x y M i hx hy hxs hys hl hxm hym
    have h := (optimal_product_constant K).mpr hK n x y M i hx hy hxs hys hl hxm hym
    rcases le_total 0 (x i - y i) with h0|h0
    · rwa [abs_of_nonneg h0] at h
    · have hp : 0 ≤ |x i - y i|^3 := by positivity
      exact le_trans (by nlinarith only [mul_nonpos_of_nonpos_of_nonneg h0 (sq_nonneg (x i - y i)),hp]) h

end KL

#print axioms KL.optimal_upward_constant
#print axioms KL.optimal_downward_constant
#print axioms KL.optimal_product_upward_constant
#print axioms KL.optimal_product_downward_constant
end

/- ======== 57   KLAffineBound ======== -/

/-!
# The cubic modulus on every affine-rank path

Only monotonicity on the closed unit interval and affinity of the
prescribed rank are needed. In particular continuity is not assumed.
-/

noncomputable section
namespace KL
open List Set

theorem affine_path_bound {n : ℕ} (γ : ℝ → Fin n → ℝ) (M : ℝ)
    (hM : (ofFn (γ 1)).sum ≤ M)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, Antitone (γ t) ∧ ∀ i, 0 ≤ γ t i)
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → L (ofFn (γ s)) (ofFn (γ t)))
    (ρ : (Fin n → ℝ) → ℝ) (w : ℝ)
    (hr : (ρ = quadRank M ∧ w = 1) ∨ (ρ = firstRank ∧ w = max M (1/2)))
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ρ (γ t) = ρ (γ 0) + (ρ (γ 1) - ρ (γ 0)) * t) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin n,
      |γ s i - γ t i|^3 ≤ 24*M*w*(ρ (γ 1) - ρ (γ 0))*|s-t| := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have bound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin n) : γ t i ≤ M := by
    have hn := nn_vector (hc t ht).2
    have hs := (hm t ht 1 h1 ht.2).sum_le hn (nn_vector (hc 1 h1).2)
    exact (List.single_le_sum hn _ (mem_ofFn.mpr ⟨i,rfl⟩)).trans (hs.trans hM)
  have ord (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (hst : s ≤ t) (i : Fin n) :
      |γ s i - γ t i|^3 ≤ 24*M*w*(ρ (γ 1) - ρ (γ 0))*|s-t| := by
    have hb : |γ s i - γ t i|^3 ≤ 24*M*w*(ρ (γ t) - ρ (γ s)) := by
      rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [mul_one]
        exact cubic_rank_bound i (hc s hs).2 (hc t ht).2 (hc s hs).1 (hc t ht).1
          (hm s hs t ht hst) (bound _ hs) (bound _ ht)
      · exact cubic_firstRank_bound i (hc s hs).2 (hc t ht).2 (hc s hs).1 (hc t ht).1
          (hm s hs t ht hst) (bound _ hs) (bound _ ht)
    rw [ha t ht,ha s hs] at hb
    rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    exact hb.trans_eq (by ring)
  intro s hs t ht i
  rcases le_total s t with h|h
  · exact ord s t hs ht h i
  rw [abs_sub_comm (γ s i),abs_sub_comm s]
  exact ord t s ht hs h i

end KL

#print axioms KL.affine_path_bound
end
