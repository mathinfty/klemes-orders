/-
Fixed truncations of the Klemes polynomials. Lean 4.24.0 / Mathlib v4.24.0.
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
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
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

/- ======== 15   KLParity ======== -/

/-!
# The even samples of truncation order two

Write E(z) = A(z²) + z B(z²) and let H be the even subsequence of the
second-order product. The identity

    H(2t) = |A(it)|² + t |B(it)|²

holds for every real t. Comparing at t and -t separates the samples
of degrees 4j and 4j+2.
-/

noncomputable section
namespace KL
open Polynomial Complex
open scoped ComplexConjugate

def evenE (x : List ℝ) := contract 2 (gen 1 x)
def oddE (x : List ℝ) := contract 2 (gen 1 x).divX

lemma coeff_evenE (x : List ℝ) (k : ℕ) : (evenE x).coeff k = F (2*k) 1 x := by
  rw [evenE,coeff_contract (by decide : (2:ℕ) ≠ 0), Nat.mul_comm k, F]

lemma coeff_oddE (x : List ℝ) (k : ℕ) : (oddE x).coeff k = F (2*k+1) 1 x := by
  rw [oddE,coeff_contract (by decide : (2:ℕ) ≠ 0), coeff_divX, Nat.mul_comm k, F]

namespace Parity

private lemma split_poly (p : ℝ[X]) :
    p = expand ℝ 2 (contract 2 p) + X * expand ℝ 2 (contract 2 p.divX) := by
  ext k
  cases k with
  | zero => simp [coeff_expand (by decide : 0 < (2:ℕ)), coeff_contract (by decide : (2:ℕ) ≠ 0)]
  | succ k =>
    rw [coeff_add,coeff_X_mul,coeff_expand (by decide : 0 < (2:ℕ)),
      coeff_expand (by decide : 0 < (2:ℕ)),coeff_contract (by decide : (2:ℕ) ≠ 0),
      coeff_contract (by decide : (2:ℕ) ≠ 0),coeff_divX]
    by_cases h : 2 ∣ k
    · rw [if_neg (by omega),if_pos h,zero_add,Nat.div_mul_cancel h]
    · have h' : 2 ∣ k+1 := by omega
      rw [if_pos h',if_neg h,add_zero,Nat.div_mul_cancel h']

lemma split_eval (p : ℝ[X]) (z : ℂ) :
    aeval z p = aeval (z^2) (contract 2 p) + z * aeval (z^2) (contract 2 p.divX) := by
  conv_lhs => rw [split_poly p]
  rw [map_add,map_mul,aeval_X,expand_aeval,expand_aeval]

lemma split_E (x : List ℝ) (z : ℂ) :
    aeval z (gen 1 x) = aeval (z^2) (evenE x) + z * aeval (z^2) (oddE x) :=
  split_eval _ _

lemma eval_P_one (a : ℝ) (z : ℂ) : aeval z (P 1 a) = 1 + a*z := by
  simp [P, Finset.sum_range_succ]

private lemma eval_P_two (a : ℝ) (z : ℂ) :
    aeval (2*z) (P 2 a) =
      aeval ((1+I)*z) (P 1 a) * aeval ((1-I)*z) (P 1 a) := by
  rw [eval_P_one,eval_P_one]
  norm_num [P, Finset.sum_range_succ, Nat.factorial]
  linear_combination (a:ℂ)^2*z^2 * I_sq

private lemma eval_gen_two (x : List ℝ) (z : ℂ) :
    aeval (2*z) (gen 2 x) =
      aeval ((1+I)*z) (gen 1 x) * aeval ((1-I)*z) (gen 1 x) := by
  induction x with
  | nil => simp [gen]
  | cons a x ih =>
    rw [gen_cons,gen_cons,map_mul,map_mul,map_mul,eval_P_two,ih]
    ring

def H (x : List ℝ) := contract 2 (gen 2 x)

private lemma polarize (x : List ℝ) (z : ℂ) :
    aeval ((2*z)^2) (H x) =
      aeval (((1+I)*z)^2) (evenE x) * aeval (((1-I)*z)^2) (evenE x) +
      ((1+I)*z)*((1-I)*z) *
        (aeval (((1+I)*z)^2) (oddE x) * aeval (((1-I)*z)^2) (oddE x)) := by
  have h (u : ℂ) :
      aeval ((2*u)^2) (H x) + 2*u * aeval ((2*u)^2) (contract 2 (gen 2 x).divX) =
      (aeval (((1+I)*u)^2) (evenE x) + ((1+I)*u) * aeval (((1+I)*u)^2) (oddE x)) *
      (aeval (((1-I)*u)^2) (evenE x) + ((1-I)*u) * aeval (((1-I)*u)^2) (oddE x)) := by
    exact (split_eval _ _).symm.trans
      ((eval_gen_two x u).trans (congrArg₂ (· * ·) (split_E _ _) (split_E _ _)))
  have hn := h (-z)
  simp only [mul_neg,neg_sq] at hn
  linear_combination (h z + hn)/2

theorem graeffe (x : List ℝ) (t : ℝ) :
    (H x).eval (2*t) =
      ‖aeval ((t:ℂ)*I) (evenE x)‖^2 + t * ‖aeval ((t:ℂ)*I) (oddE x)‖^2 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((t:ℂ)/2) (by decide : 0 < (2:ℕ))
  have h₁ : (2*z)^2 = ((2*t:ℝ):ℂ) := by rw [mul_pow,hz]; push_cast; ring
  have h₂ : ((1+I)*z)^2 = t*I := by
    rw [mul_pow,hz]
    linear_combination (t:ℂ)/2 * I_sq
  have h₃ : ((1-I)*z)^2 = conj ((t:ℂ)*I) := by
    rw [mul_pow,hz,map_mul,conj_ofReal,conj_I]
    linear_combination (t:ℂ)/2 * I_sq
  have h₄ : ((1+I)*z)*((1-I)*z) = t := by
    linear_combination -z^2 * I_sq + 2 * hz
  have h := polarize x z
  rw [h₁,h₂,h₃,h₄,aeval_conj,aeval_conj,mul_conj,mul_conj] at h
  apply ofReal_injective
  rw [Complex.sq_norm, Complex.sq_norm, ofReal_add,ofReal_mul]
  exact (aeval_ofReal (K := ℂ) (H x) (2*t)).symm.trans h

private lemma split_real (p : ℝ[X]) (s : ℝ) :
    p.eval s = (contract 2 p).eval (s^2) + s * (contract 2 p.divX).eval (s^2) := by
  conv_lhs => rw [split_poly p]
  rw [← coe_aeval_eq_eval,map_add,map_mul,aeval_X,expand_aeval,expand_aeval]
  rfl

private lemma eval_le {p q : ℝ[X]} (h : ∀ j, p.coeff j ≤ q.coeff j) (s : ℝ) (hs : 0 ≤ s) :
    p.eval s ≤ q.eval s := by
  let n := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < n := Nat.lt_succ_of_le (le_max_left _ _)
  have hq : q.natDegree < n := Nat.lt_succ_of_le (le_max_right _ _)
  rw [eval_eq_sum_range' hp,eval_eq_sum_range' hq]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h i) (pow_nonneg hs i))

private lemma sq_split (x : List ℝ) (t : ℝ) :
    ‖aeval ((t:ℂ)*I) (evenE x)‖^2 = (contract 2 (H x)).eval ((2*t)^2) ∧
    t * ‖aeval ((t:ℂ)*I) (oddE x)‖^2 =
      t * (2*(contract 2 (H x).divX).eval ((2*t)^2)) := by
  have h := graeffe x t
  have hn := graeffe x (-t)
  have hz : ((-t:ℝ):ℂ)*I = conj ((t:ℂ)*I) := by simp
  rw [hz,aeval_conj,aeval_conj,Complex.norm_conj,Complex.norm_conj,
      split_real,mul_neg,neg_sq] at hn
  rw [split_real] at h
  constructor <;> linarith only [h,hn]

end Parity

open Parity

theorem parity_norm {x y : List ℝ}
    (h : ∀ k : ℕ, F (2*k) 2 x ≤ F (2*k) 2 y) (t : ℝ) :
    ‖aeval ((t:ℂ)*I) (evenE x)‖ ≤ ‖aeval ((t:ℂ)*I) (evenE y)‖ ∧
    ‖aeval ((t:ℂ)*I) (oddE x)‖ ≤ ‖aeval ((t:ℂ)*I) (oddE y)‖ := by
  have hH (k : ℕ) : (H x).coeff k ≤ (H y).coeff k := by
    simp only [H, coeff_contract (by decide : (2:ℕ) ≠ 0),Nat.mul_comm k]
    exact h k
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [(sq_split x t).1,(sq_split y t).1]
    apply eval_le _ _ (sq_nonneg _)
    intro j
    rw [coeff_contract (by decide : (2:ℕ) ≠ 0),coeff_contract (by decide : (2:ℕ) ≠ 0)]
    exact hH _
  · have aux (u : ℝ) (hu : u ≠ 0) :
        ‖aeval ((u:ℂ)*I) (oddE x)‖ ≤ ‖aeval ((u:ℂ)*I) (oddE y)‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [mul_left_cancel₀ hu (sq_split x u).2, mul_left_cancel₀ hu (sq_split y u).2]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply eval_le _ _ (sq_nonneg _)
      intro j
      simp only [coeff_contract (by decide : (2:ℕ) ≠ 0), coeff_divX]
      exact hH _
    have hc (p : ℝ[X]) : Continuous (fun u : ℝ => ‖aeval ((u:ℂ)*I) p‖) := by
      exact (p.continuous_aeval.comp (Complex.continuous_ofReal.mul continuous_const)).norm
    by_cases ht : t = 0
    · subst t
      apply le_of_tendsto_of_tendsto ((hc _).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))) ((hc _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact aux u hu
    · exact aux t ht

end KL

#print axioms KL.Parity.graeffe
#print axioms KL.parity_norm
end

/- ======== 16   KLParityRoots ======== -/

/-!
# Nonvanishing of the even and odd subsequences

If Re(w) > 0 then each factor |1+aw| dominates |1-aw| for a ≥ 0.
The comparison is strict for any positive factor. At a nonzero point
z of the closed right half-plane one of its square roots has positive
real part, excluding zeros of both subsequences.
-/

noncomputable section
namespace KL
open Polynomial Complex Parity

private lemma choose_sqrt {z : ℂ} (hz : 0 ≤ z.re) (hne : z ≠ 0) :
    ∃ w : ℂ, w^2 = z ∧ 0 < w.re := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < (2:ℕ))
  rcases lt_trichotomy 0 w.re with h|h|h
  · exact ⟨w,hw,h⟩
  · rw [← hw,pow_two,mul_re,← h] at hz
    have hi : w.im = 0 := by nlinarith
    have h0 : w = 0 := Complex.ext h.symm hi
    rw [h0,zero_pow (by decide : 2 ≠ 0)] at hw
    exact (hne hw.symm).elim
  · exact ⟨-w, by rwa [neg_sq], by simpa using neg_pos.mpr h⟩

private lemma norm_head {w : ℂ} {a : ℝ} (hw : 0 < w.re) (ha : 0 < a) :
    ‖aeval (-w) (P 1 a)‖ < ‖aeval w (P 1 a)‖ := by
  rw [eval_P_one, eval_P_one, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm,Complex.sq_norm,normSq_apply,normSq_apply]
  simp only [add_re,add_im,one_re,one_im,mul_re,mul_im,neg_re,neg_im,
    ofReal_re,ofReal_im,zero_mul,zero_add,sub_zero]
  linarith only [mul_pos ha hw]

private lemma norm_weak {x : List ℝ} (hx : NN x) {w : ℂ} (hw : 0 < w.re) :
    ‖aeval (-w) (gen 1 x)‖ ≤ ‖aeval w (gen 1 x)‖ ∧ 0 < ‖aeval w (gen 1 x)‖ := by
  induction x with
  | nil => simp [gen]
  | cons a x ih =>
    obtain ⟨ha,hx'⟩ := nn_cons.mp hx
    rcases ha.eq_or_lt with he|he
    · subst a
      simpa only [gen_cons,P_zero,one_mul] using ih hx'
    obtain ⟨h₁,h₂⟩ := ih hx'
    have h := norm_head hw he
    rw [gen_cons,map_mul,map_mul,norm_mul,norm_mul]
    exact ⟨mul_le_mul h.le h₁ (norm_nonneg _) (norm_nonneg _),
      mul_pos ((norm_nonneg _).trans_lt h) h₂⟩

private lemma norm_strict {x : List ℝ} (hx : NN x) (hp : ∃ a ∈ x, 0 < a)
    {w : ℂ} (hw : 0 < w.re) :
    ‖aeval (-w) (gen 1 x)‖ < ‖aeval w (gen 1 x)‖ := by
  obtain ⟨a,ha,ha'⟩ := hp
  have perm := List.perm_cons_erase ha
  obtain ⟨h₁,h₂⟩ := norm_weak (nn_cons.mp (hx.perm perm)).2 hw
  rw [gen_perm perm,gen_cons,map_mul,map_mul,norm_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right (norm_head hw ha') h₂)

lemma first_elementary (x : List ℝ) : F 1 1 x = x.sum := by
  induction x with
  | nil => simp [F,gen,coeff_one]
  | cons a x ih =>
    have h := F_zero x 1
    unfold F at h ih ⊢
    rw [gen_cons,show P 1 a = 1 + C a * X by simp [P,Finset.sum_range_succ],add_mul,
      one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,h,ih,List.sum_cons]
    ring

theorem parity_stable {x : List ℝ} (hx : NN x) (hp : ∃ u ∈ x, 0 < u)
    (z : ℂ) (hz : 0 ≤ z.re) :
    aeval z (evenE x) ≠ 0 ∧ aeval z (oddE x) ≠ 0 := by
  by_cases h : z = 0
  · subst z
    obtain ⟨u,hu,hu'⟩ := hp
    have hs := hu'.trans_le (List.single_le_sum hx u hu)
    have h0 (p : ℝ[X]) : aeval (0:ℂ) p = (p.coeff 0 : ℂ) := by
      rw [coeff_zero_eq_eval_zero]
      simpa using aeval_ofReal (K := ℂ) p 0
    rw [h0,h0,coeff_evenE,coeff_oddE]
    simp [F_zero,first_elementary,hs.ne']
  obtain ⟨w,hw,hw'⟩ := choose_sqrt hz h
  have hs := norm_strict hx hp hw'
  rw [split_E,split_E,neg_sq,hw] at hs
  constructor
  · intro he
    simp [he] at hs
  · intro he
    simp [he] at hs

end KL

#print axioms KL.parity_stable
end

/- ======== 17   KLHalfPlane ======== -/

/-!
# A comparison principle on the imaginary axis

A little damping lets us apply the maximum modulus principle on a
bounded half disk. The proof imposes no degree comparison on U and V
and allows constant denominators.
-/

noncomputable section
namespace KL
namespace HalfPlane
open Polynomial Complex Set Filter Bornology Topology Metric

variable {U V : ℝ[X]} {z : ℂ} {ε : ℝ}

def damp (ε : ℝ) (z : ℂ) : ℂ := 1 + (ε:ℂ)*z

lemma damp_one (he : 0 < ε) (hz : 0 ≤ z.re) : 1 ≤ ‖damp ε z‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  simp only [damp,add_re,one_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg he.le hz)

lemma damp_scale (he : 0 < ε) (hz : 0 ≤ z.re) : ε*‖z‖ ≤ 2*‖damp ε z‖ := by
  have h := norm_sub_le (damp ε z) 1
  rw [show damp ε z - 1 = (ε:ℂ)*z by simp [damp],norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos he,norm_one] at h
  linarith only [h,damp_one he hz]

lemma polynomial_growth (U : ℝ[X]) (he : 0 < ε) :
    ∃ K : ℝ, ∀ z : ℂ, 0 ≤ z.re → ‖aeval z U‖ ≤ K * ‖damp ε z‖^U.natDegree := by
  refine ⟨∑ i ∈ Finset.range (U.natDegree+1), ‖U.coeff i‖ * (2/ε)^i,fun z hz => ?_⟩
  rw [aeval_eq_sum_range,Finset.sum_mul]
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hb : ‖z‖ ≤ 2/ε * ‖damp ε z‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ he,mul_comm]
    exact damp_scale he hz
  rw [norm_smul,norm_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := pow_le_pow_left₀ (norm_nonneg _) hb i
  rw [mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (damp_one he hz) hi') (by positivity))

lemma denominator_growth (hv : aeval (0:ℂ) V ≠ 0) :
    ∃ m R : ℝ, 0 < m ∧ ∀ z : ℂ, R ≤ ‖z‖ → m ≤ ‖aeval z V‖ := by
  let p := V.map (algebraMap ℝ ℂ)
  have he (z : ℂ) : aeval z V = eval z p := (eval_map_algebraMap V z).symm
  rcases lt_or_ge 0 p.degree with hd|hd
  · have hg : Tendsto (fun z : ℂ => ‖eval z p‖) (cobounded ℂ) atTop :=
      p.tendsto_norm_atTop hd (z := fun z => z) tendsto_norm_cobounded_atTop
    obtain ⟨R,_,hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp
      (hg.eventually_ge_atTop 1)
    exact ⟨1,R,one_pos,fun z hz => (he z).symm ▸ hR hz⟩
  refine ⟨‖aeval (0:ℂ) V‖,0,norm_pos_iff.mpr hv,fun z _ => ?_⟩
  rw [he,he,eq_C_of_degree_le_zero hd,eval_C,eval_C]

lemma far_bound (U : ℝ[X]) (he : 0 < ε) (hv : aeval (0:ℂ) V ≠ 0) :
    ∃ R : ℝ, ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ →
      ‖aeval z U‖ ≤ ‖aeval z V‖ * ‖damp ε z‖^(U.natDegree+1) := by
  obtain ⟨K,hK⟩ := polynomial_growth U he
  obtain ⟨m,R,hm,hR⟩ := denominator_growth hv
  refine ⟨max R ((2*(K/m))/ε),fun z hz hr => ?_⟩
  obtain ⟨hr₁,hr₂⟩ := max_le_iff.mp hr
  have h := (div_le_iff₀ he).mp hr₂
  have hk : K ≤ ‖damp ε z‖ * m := (div_le_iff₀ hm).mp (by linarith only [h,damp_scale he hz])
  have hv' := hR z hr₁
  have hh := hk.trans (mul_le_mul_of_nonneg_left hv' (norm_nonneg _))
  refine (hK z hz).trans ((mul_le_mul_of_nonneg_right hh (pow_nonneg (norm_nonneg _) _)).trans ?_)
  rw [pow_succ]
  exact le_of_eq (by ring)

lemma bounded_half_disk {f : ℂ → ℂ} (hd : ∀ z : ℂ, 0 ≤ z.re → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ 1)
    {R : ℝ} (hf : ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → ‖f z‖ ≤ 1)
    (hz : 0 ≤ z.re) : ‖f z‖ ≤ 1 := by
  let H := {w : ℂ | 0 ≤ w.re}
  let B := closedBall (0:ℂ) (max R ‖z‖)
  have hH : IsClosed H := isClosed_le continuous_const Complex.continuous_re
  have hB : IsClosed B := isClosed_closedBall
  have hd' : DifferentiableOn ℂ f (closure (H ∩ B)) := by
    rw [(hH.inter hB).closure_eq]
    exact fun w hw => (hd w hw.1).differentiableWithinAt
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall.subset (inter_subset_right (s := H) (t := B))) hd'.diffContOnCl
  · intro w hw
    rcases frontier_inter_subset H B hw with h|h
    · have h' := h.1
      rw [show frontier H = {w : ℂ | w.re = 0} from Complex.frontier_setOf_le_re 0] at h'
      exact hb _ h'
    have hwH := h.1
    rw [hH.closure_eq] at hwH
    have hwB : w ∈ sphere (0:ℂ) (max R ‖z‖) := frontier_closedBall_subset_sphere h.2
    rw [mem_sphere,dist_zero_right] at hwB
    exact hf _ hwH (hwB.symm ▸ le_max_left _ _)
  exact subset_closure ⟨hz,by simp [B]⟩

end HalfPlane
end KL
end

/- ======== 18   KLStable ======== -/

/-!
# Coefficients of a real Hurwitz-stable polynomial

At each point in the closed right half-plane every root contributes a
strictly positive real part to the logarithmic derivative. This preserves
stability under differentiation and also fixes the sign at zero.
-/

noncomputable section
namespace KL
open Polynomial

private lemma reciprocal_sum_pos (z : ℂ) (s : Multiset ℂ) (hne : s ≠ 0)
    (h : ∀ ρ ∈ s, ρ.re < z.re) :
    0 < ((s.map fun ρ => 1/(z-ρ)).sum).re := by
  induction s using Multiset.induction_on with
  | empty => exact False.elim (hne rfl)
  | @cons ρ s ih =>
    have hp : 0 < (z-ρ).re := by
      rw [Complex.sub_re]
      exact sub_pos.mpr (h ρ (Multiset.mem_cons_self _ _))
    have hnr : z-ρ ≠ 0 := by
      intro he
      rw [he,Complex.zero_re] at hp
      exact lt_irrefl _ hp
    have ht : 0 ≤ ((s.map fun u => 1/(z-u)).sum).re := by
      by_cases hs : s = 0
      · simp [hs]
      exact (ih hs (fun u hu => h u (Multiset.mem_cons_of_mem hu))).le
    rw [Multiset.map_cons,Multiset.sum_cons,Complex.add_re,one_div,Complex.inv_re]
    exact add_pos_of_pos_of_nonneg (div_pos hp (Complex.normSq_pos.mpr hnr)) ht

lemma stable_log_derivative {p : ℝ[X]} (hd : p.natDegree ≠ 0)
    (hs : ∀ z : ℂ, 0 ≤ z.re → Polynomial.aeval z p ≠ 0)
    {z : ℂ} (hz : 0 ≤ z.re) :
    0 < (Polynomial.aeval z (derivative p) / Polynomial.aeval z p).re := by
  let q := p.map (algebraMap ℝ ℂ)
  have he (w : ℂ) (hw : 0 ≤ w.re) : q.eval w ≠ 0 := by
    rw [show q = p.map (algebraMap ℝ ℂ) by rfl,eval_map_algebraMap]
    exact hs w hw
  have hq : q ≠ 0 := by
    intro h
    exact he z hz (by rw [h,eval_zero])
  have hsp := IsAlgClosed.splits q
  have hn : q.roots ≠ 0 := by
    rw [← Multiset.card_pos, splits_iff_card_roots.mp hsp]
    unfold q
    rw [natDegree_map]
    exact Nat.pos_of_ne_zero hd
  have hr (ρ : ℂ) (hρ : ρ ∈ q.roots) : ρ.re < z.re := by
    have hneg : ρ.re < 0 := lt_of_not_ge (fun h => he ρ h ((mem_roots hq).mp hρ))
    exact hneg.trans_le hz
  have hu := reciprocal_sum_pos z q.roots hn hr
  rw [← eval_derivative_div_eval_of_ne_zero_of_splits hsp (he z hz)] at hu
  unfold q at hu
  rwa [derivative_map, eval_map_algebraMap, eval_map_algebraMap] at hu

lemma stable_derivative {p : ℝ[X]} (h0 : 0 < p.coeff 0) (hd : p.natDegree ≠ 0)
    (hs : ∀ z : ℂ, 0 ≤ z.re → Polynomial.aeval z p ≠ 0) :
    0 < (derivative p).coeff 0 ∧
      ∀ z : ℂ, 0 ≤ z.re → Polynomial.aeval z (derivative p) ≠ 0 := by
  constructor
  · have h := stable_log_derivative hd hs (z := 0) le_rfl
    rw [← eval_map_algebraMap, ← eval_map_algebraMap, ← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero, coeff_map, coeff_map, Complex.coe_algebraMap,
      ← Complex.ofReal_div, Complex.ofReal_re, lt_div_iff₀ h0, zero_mul] at h
    exact h
  intro z hz he
  have h := stable_log_derivative hd hs hz
  rw [he,zero_div,Complex.zero_re] at h
  exact lt_irrefl _ h

theorem stable_coeff_pos {p : ℝ[X]} (h0 : 0 < p.coeff 0)
    (hs : ∀ z : ℂ, 0 ≤ z.re → Polynomial.aeval z p ≠ 0)
    {i : ℕ} (hi : i ≤ p.natDegree) : 0 < p.coeff i := by
  induction i generalizing p with
  | zero => exact h0
  | succ i ih =>
    have hd : p.natDegree ≠ 0 := by omega
    obtain ⟨h1,hsp⟩ := stable_derivative h0 hd hs
    have hp : p ≠ 0 := fun h => hd (by rw [h,natDegree_zero])
    have hj : i ≤ p.natDegree-1 := by omega
    have hl : p.natDegree-1 ≤ (derivative p).natDegree := by
      apply le_natDegree_of_ne_zero
      rw [coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ p.natDegree)]
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (by positivity)
    have hpos := ih h1 hsp (hj.trans hl)
    rw [coeff_derivative] at hpos
    exact pos_of_mul_pos_left hpos (by positivity)

theorem stable_nonneg {p : ℝ[X]} (h0 : 0 < p.coeff 0)
    (hs : ∀ z : ℂ, 0 ≤ z.re → Polynomial.aeval z p ≠ 0) : ∀ i, 0 ≤ p.coeff i := by
  intro i
  rcases le_or_gt i p.natDegree with hi|hi
  · exact (stable_coeff_pos h0 hs hi).le
  rw [coeff_eq_zero_of_natDegree_lt hi]

end KL

#print axioms KL.stable_coeff_pos
#print axioms KL.stable_nonneg
end

/- ======== 19   KLAxis ======== -/

/-!
# Boundary modulus determines coefficient inequalities for a stable upper polynomial

Only the upper polynomial is required to have no zero in the closed
right half-plane. There is no reality assumption on any of its roots.
-/

noncomputable section
namespace KL
open Polynomial Complex Set Filter Topology
open HalfPlane

variable {U V : ℝ[X]} {z : ℂ}

lemma damped_comparison (huv : ∀ t : ℝ, ‖aeval ((t:ℂ)*I) U‖ ≤ ‖aeval ((t:ℂ)*I) V‖)
    (hv : ∀ z : ℂ, 0 ≤ z.re → aeval z V ≠ 0) (hz : 0 ≤ z.re) {ε : ℝ} (he : 0 < ε) :
    ‖aeval z U‖ ≤ ‖aeval z V‖ * ‖damp ε z‖^(U.natDegree+1) := by
  let m := U.natDegree+1
  let f : ℂ → ℂ := fun w => aeval w U / (aeval w V * damp ε w ^ m)
  have hden (w : ℂ) (hw : 0 ≤ w.re) : aeval w V * damp ε w^m ≠ 0 :=
    mul_ne_zero (hv w hw) (pow_ne_zero _ (norm_pos_iff.mp (zero_lt_one.trans_le (damp_one he hw))))
  have hiff (w : ℂ) (hw : 0 ≤ w.re) : ‖f w‖ ≤ 1 ↔ ‖aeval w U‖ ≤ ‖aeval w V‖ * ‖damp ε w‖^m := by
    unfold f
    rw [norm_div,div_le_one (norm_pos_iff.mpr (hden w hw)),norm_mul,norm_pow]
  have hd (w : ℂ) (hw : 0 ≤ w.re) : DifferentiableAt ℂ f w := by
    have h : DifferentiableAt ℂ (damp ε) w := by
      unfold damp
      fun_prop
    exact (U.differentiable_aeval w).div ((V.differentiable_aeval w).mul (h.pow _)) (hden w hw)
  have hb (w : ℂ) (hw : w.re = 0) : ‖f w‖ ≤ 1 := by
    apply (hiff w hw.ge).mpr
    have heq : (w.im:ℂ)*I = w := by
      apply Complex.ext <;> simp [hw]
    have hle := huv w.im
    rw [heq] at hle
    exact hle.trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (damp_one he hw.ge)))
  obtain ⟨R,hR⟩ := far_bound U he (hv 0 le_rfl)
  apply (hiff z hz).mp
  exact bounded_half_disk hd hb (R := R) (fun w hw hr => (hiff w hw).mpr (hR w hw hr)) hz

theorem right_comparison (huv : ∀ t : ℝ, ‖aeval ((t:ℂ)*I) U‖ ≤ ‖aeval ((t:ℂ)*I) V‖)
    (hv : ∀ z : ℂ, 0 ≤ z.re → aeval z V ≠ 0) (hz : 0 ≤ z.re) :
    ‖aeval z U‖ ≤ ‖aeval z V‖ := by
  have hc : Continuous (fun ε : ℝ => ‖aeval z V‖ * ‖damp ε z‖^(U.natDegree+1)) :=
    continuous_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm.pow _)
  have ht := (hc.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hh := ge_of_tendsto ht (show ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖aeval z U‖ ≤ ‖aeval z V‖ * ‖damp ε z‖^(U.natDegree+1) from by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact damped_comparison huv hv hz hε)
  simpa [damp] using hh

lemma axis_constant (U : ℝ[X]) : aeval (0:ℂ) U = (U.coeff 0 : ℂ) := by
  rw [← eval_map_algebraMap,← coeff_zero_eq_eval_zero,coeff_map]
  rfl

lemma stable_difference (huv : ∀ t : ℝ, ‖aeval ((t:ℂ)*I) U‖ ≤ ‖aeval ((t:ℂ)*I) V‖)
    (hv : ∀ z : ℂ, 0 ≤ z.re → aeval z V ≠ 0) {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1)
    (z : ℂ) (hz : 0 ≤ z.re) : aeval z (V - C s * U) ≠ 0 := by
  rw [map_sub,map_mul,aeval_C,sub_ne_zero]
  intro he
  have hvu := right_comparison huv hv hz
  have hlt := mul_lt_mul_of_pos_right hs1 (norm_pos_iff.mpr (hv z hz))
  have hnorm : ‖aeval z V‖ = s * ‖aeval z U‖ := by
    conv_lhs => rw [he]
    change ‖(s:ℂ)*_‖ = _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
  exact (lt_irrefl ‖aeval z V‖) (calc
    ‖aeval z V‖ = s * ‖aeval z U‖ := hnorm
    _ ≤ s * ‖aeval z V‖ := mul_le_mul_of_nonneg_left hvu hs
    _ < ‖aeval z V‖ := by simpa using hlt)

/-- The boundary data on the imaginary axis suffice for the entire
coefficientwise order, provided the upper polynomial is strictly stable. -/
theorem axis_coeff_le (huv : ∀ t : ℝ, ‖aeval ((t:ℂ)*I) U‖ ≤ ‖aeval ((t:ℂ)*I) V‖)
    (hv0 : 0 < V.coeff 0) (hv : ∀ z : ℂ, 0 ≤ z.re → aeval z V ≠ 0)
    (i : ℕ) : U.coeff i ≤ V.coeff i := by
  have h0 := huv 0
  simp only [ofReal_zero,zero_mul,axis_constant,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hv0] at h0
  have hr : U.coeff 0 ≤ V.coeff 0 := (le_abs_self _).trans h0
  have he : ∀ᶠ s : ℝ in 𝓝[<] 1, s * U.coeff i ≤ V.coeff i := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with s hs hp
    have hs' : s < 1 := hs
    have hp' : 0 ≤ s := (show 0 < s from hp).le
    have hpos : 0 < (V - C s * U).coeff 0 := by
      rw [coeff_sub,coeff_C_mul,sub_pos]
      exact (mul_le_mul_of_nonneg_left hr hp').trans_lt (mul_lt_of_lt_one_left hv0 hs')
    have hi := stable_nonneg hpos (stable_difference huv hv hp' hs') i
    rwa [coeff_sub,coeff_C_mul,sub_nonneg] at hi
  have hc : Continuous (fun s : ℝ => s * U.coeff i) := continuous_id'.mul continuous_const
  simpa using le_of_tendsto ((hc.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds) he

end KL
#print axioms KL.right_comparison
#print axioms KL.axis_coeff_le
end

/- ======== 20   KLMode ======== -/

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

/- ======== 21   KLModeProduct ======== -/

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

/- ======== 22   KLSlopes ======== -/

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

/- ======== 23   KLInfBasic ======== -/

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

/- ======== 24   KLInfReverse ======== -/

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

/- ======== 25   KLSeparation ======== -/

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

/- ======== 26   KLInfSmall ======== -/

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

/- ======== 27   KLInfForward ======== -/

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

/- ======== 28   KLSparse ======== -/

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

/- ======== 29   KLWindow ======== -/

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

/- ======== 30   KLSampling ======== -/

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

/- ======== 31   KLUniversal ======== -/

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

/- ======== 32   KLOccupancy ======== -/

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

/- ======== 33   KLProbability ======== -/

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

/- ======== 34   KLTouch ======== -/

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

/- ======== 35   KLScale ======== -/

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

/- ======== 36   KLNesting ======== -/

/-!
# The comparison at cutoff two implies the one at cutoff one

Only even degrees of the second family are required. This settles the
first adjacent pair in the question on p. 8 of arXiv:1002.3938.
The two totals need not be equal.
-/

noncomputable section
namespace KL
open List Polynomial

variable {x y : List ℝ}

/-- The two Graeffe comparisons recover both parity subsequences of
the elementary symmetric functions. -/
theorem two_even_implies_one (hx : NN x) (hy : NN y)
    (h : ∀ k : ℕ, 1 ≤ k → F (2*k) 2 x ≤ F (2*k) 2 y) :
    ∀ k : ℕ, F k 1 x ≤ F k 1 y := by
  by_cases hp : ∃ u ∈ y, 0 < u
  · have h' (k : ℕ) : F (2*k) 2 x ≤ F (2*k) 2 y := by
      cases k with
      | zero => simp only [mul_zero,F_zero,le_refl]
      | succ k => exact h _ (Nat.succ_pos k)
    have he : 0 < (evenE y).coeff 0 := by rw [coeff_evenE,mul_zero,F_zero]; exact one_pos
    have ho : 0 < (oddE y).coeff 0 := by
      rw [coeff_oddE,mul_zero,zero_add,first_elementary]
      obtain ⟨u,hu,hup⟩ := hp
      exact hup.trans_le (List.single_le_sum hy _ hu)
    have hec := axis_coeff_le (fun t => (parity_norm h' t).1) he
      (fun z hz => (parity_stable hy hp z hz).1)
    have hoc := axis_coeff_le (fun t => (parity_norm h' t).2) ho
      (fun z hz => (parity_stable hy hp z hz).2)
    intro k
    by_cases hk : k % 2 = 0
    · have hle := hec (k/2)
      rwa [coeff_evenE,coeff_evenE,show 2*(k/2) = k by omega] at hle
    have hle := hoc (k/2)
    rwa [coeff_oddE,coeff_oddE,show 2*(k/2)+1 = k by omega] at hle
  push_neg at hp
  have hy0 := List.sum_eq_zero (l := y) (fun u hu => le_antisymm (hp u hu) (hy u hu))
  have hs := (mass_comparison hx hy (by decide : 1 ≤ 2) (le_refl 2)).mp (h 1 le_rfl)
  have hl : L x y := fun t ht =>
    (Psi_sumBound x ht).trans (hs.trans (hy0.le.trans (Psi_nonneg hy ht)))
  exact FOrder_of_L hx hy hl 1 le_rfl

theorem two_implies_one (hx : NN x) (hy : NN y) (h : ∀ k : ℕ, F k 2 x ≤ F k 2 y) :
    ∀ k : ℕ, F k 1 x ≤ F k 1 y :=
  two_even_implies_one hx hy (fun _ _ => h _)

theorem two_even_finite {n : ℕ} (hx : NN x) (hy : NN y) (hxn : x.length ≤ n)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n → F (2*k) 2 x ≤ F (2*k) 2 y) :
    ∀ k : ℕ, F k 1 x ≤ F k 1 y := by
  apply two_even_implies_one hx hy
  intro k hk
  rcases le_or_gt k n with hkn|hkn
  · exact h k hk hkn
  rw [degree_bound x (by omega)]
  exact gen_pos 2 hy _

end KL
#print axioms KL.two_even_implies_one
#print axioms KL.two_implies_one
#print axioms KL.two_even_finite
end

/- ======== 37   KLNestingExample ======== -/

/-!
# The first two truncation orders are genuinely distinct
-/

noncomputable section
namespace KL
open Polynomial

private lemma triple_compare (k : ℕ) (hk : k ≤ 3) :
    F k 1 [7,6,1] ≤ F k 1 [8,4,2] := by
  have h (r : ℕ) : gen r [] = 1 := by simp [gen]
  interval_cases k <;>
    norm_num [F, gen_cons, h, mul_one, coeff_mul, coeff_P,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.factorial]

theorem one_not_two :
    (∀ k : ℕ, F k 1 [7,6,1] ≤ F k 1 [8,4,2]) ∧
    F 3 2 [8,4,2] < F 3 2 [7,6,1] := by
  constructor
  · intro k
    by_cases h : k ≤ 3
    · exact triple_compare k h
    · rw [degree_bound _ (by simp; omega), degree_bound _ (by simp; omega)]
  · have h (r : ℕ) : gen r [] = 1 := by simp [gen]
    norm_num [F, gen_cons, h, mul_one, coeff_mul, coeff_P,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.factorial]

end KL
end

/- ======== 38   KLNonNesting ======== -/

/-!
# No smaller positive truncation order implies a larger one

The counterexamples are positive equal-mass triples. We use the derivative
at (4,2,1) and give a coefficientwise positivity certificate. In particular,
this argument does not assume any three-variable comparison criterion.
-/

noncomputable section
namespace KL
namespace NonNesting
open Polynomial Filter Topology Set

variable {r s k : ℕ}

private lemma four_pow (i : ℕ) : (4:ℝ)^i = ((2:ℝ)^i)^2 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

/-- Cauchy--Schwarz for the pair of exponents i,j in a convolution. -/
private lemma midpoint (r : ℕ) : Pos (P r 4 * P r 1 - P r 2 * P r 2) := by
  intro k
  let f (ij : ℕ × ℕ) := (P r 4).coeff ij.1 * (P r 1).coeff ij.2 -
    (P r 2).coeff ij.1 * (P r 2).coeff ij.2
  have he : (P r 4 * P r 1 - P r 2 * P r 2).coeff k =
      ∑ ij ∈ Finset.antidiagonal k, f ij := by
    rw [coeff_sub, coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
  rw [he]
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 2 by norm_num)
  rw [two_mul]
  nth_rw 2 [← Finset.Nat.sum_antidiagonal_swap]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  rintro ⟨i,j⟩ _
  by_cases hi : i ≤ r
  · by_cases hj : j ≤ r
    · simp only [f, Prod.swap_prod_mk, coeff_P, if_pos hi, if_pos hj, one_pow, four_pow]
      convert div_nonneg (sq_nonneg ((2:ℝ)^i - 2^j))
        (show 0 ≤ (i.factorial:ℝ) * j.factorial by positivity) using 1
      field_simp
      ring
    · simp [f, coeff_P, hj]
  · simp [f, coeff_P, hi]

def wing (r : ℕ) := C ((2:ℝ)^r) * P r 1 - P r 2

private lemma wing_pos (r : ℕ) : Pos (wing r) := by
  intro i
  rw [wing, coeff_sub, coeff_C_mul, coeff_P, coeff_P]
  by_cases h : i ≤ r
  · rw [if_pos h, if_pos h, one_pow, ← mul_div_assoc, mul_one, ← sub_div]
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) h)) (by positivity)
  · simp [h]

private lemma strict_wing (hk : k < 2*r) :
    0 < (P r 4 * wing r).coeff k := by
  let i := min r k
  let j := k-i
  have hi : i ≤ r := min_le_left _ _
  have hj : j < r := by unfold j i; omega
  have hau : 0 < (P r 4).coeff i := by
    rw [coeff_P, if_pos hi]
    positivity
  have hav : 0 < (wing r).coeff j := by
    rw [wing, coeff_sub, coeff_C_mul, coeff_P, coeff_P, if_pos hj.le, if_pos hj.le,
      one_pow, ← mul_div_assoc, mul_one, ← sub_div]
    exact div_pos (sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) hj)) (by positivity)
  rw [coeff_mul]
  refine lt_of_lt_of_le (mul_pos hau hav) ?_
  exact Finset.single_le_sum
    (f := fun ij : ℕ × ℕ => (P r 4).coeff ij.1 * (wing r).coeff ij.2)
    (fun ij _ => mul_nonneg (P_pos r (by norm_num : (0:ℝ) ≤ 4) _) (wing_pos r _))
    (Finset.mem_antidiagonal.mpr (show (i,j).1 + (i,j).2 = k from
      Nat.add_sub_of_le (min_le_right _ _)))

def Q (r : ℕ) (q : ℝ) :=
  C (q * 2^r) * P r 4 * P r 1 - C (q-1) * P r 4 * P r 2 -
    C ((4:ℝ)^r) * P r 2 * P r 1

private lemma Q_pos (hk : k < 2*r) :
    0 < (Q r (2^r+2)).coeff k := by
  have hp : Pos (P r 4 - P r 2) := by
    intro i
    rw [coeff_sub, coeff_P, coeff_P]
    split
    · exact sub_nonneg.mpr (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity))
    · simp
  have he : Q r (2^r+2) =
      C ((2:ℝ)^r) * ((P r 4 - P r 2) * wing r + (P r 4 * P r 1 - P r 2 * P r 2)) +
      P r 4 * wing r := by
    rw [Q, wing, four_pow]
    simp only [map_mul, map_add, map_sub, map_one, map_ofNat, map_pow]
    ring
  rw [he, coeff_add]
  exact add_pos_of_nonneg_of_pos
    ((((hp.mul (wing_pos r)).add (midpoint r))).smul (by positivity) k)
    (strict_wing hk)

private lemma Q_neg (hr : 1 ≤ r) (hrs : r < s) :
    (Q s (2^r+2)).coeff 0 < 0 := by
  have h : (2:ℝ)^r + 2 < 2^s + 1 := by
    have h₁ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hrs
    have h₂ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr
    rw [pow_succ] at h₁
    norm_num at h₂
    linarith
  have hs : 1 < (2:ℝ)^s := one_lt_pow₀ (by norm_num) (by omega)
  simp [Q, coeff_mul, coeff_P, four_pow, -map_pow]
  nlinarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr hs)]

def triple (q u : ℝ) : List ℝ := [4+u,2-q*u,1+(q-1)*u]

private lemma expand (hr : 1 ≤ r) (x : ℝ) :
    dP r x = X * P r x - C (x^r) * C ((r.factorial : ℝ)⁻¹) * X^(r+1) := by
  unfold dP P
  rw [Nat.sub_add_cancel hr, Finset.sum_range_succ, div_eq_mul_inv, map_mul]
  ring

private lemma deriv (hr : 1 ≤ r) (q : ℝ) :
    CoeffDeriv (fun u => gen r (triple q u))
      (X^(r+1) * (C ((r.factorial:ℝ)⁻¹) * Q r q)) 0 := by
  have h₁ : HasDerivAt (fun u : ℝ => 4+u) 1 0 := (hasDerivAt_id' _).const_add _
  have h₂ : HasDerivAt (fun u : ℝ => 2-q*u) (-q) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul q).const_sub 2)
  have h₃ : HasDerivAt (fun u : ℝ => 1+(q-1)*u) (q-1) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (q-1)).const_add 1)
  have h := (coeffDeriv_P hr h₁).mul ((coeffDeriv_P hr h₂).mul (coeffDeriv_P hr h₃))
  convert h using 1
  · simp [gen, triple]
  · simp only [Q, mul_zero, sub_zero, add_zero, expand hr, one_pow, map_one,
      map_neg, map_mul, map_sub]
    ring

private lemma improves {f : ℝ → ℝ} {v : ℝ} (h : HasDerivAt f v 0) (hv : 0 < v) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, f 0 < f u := by
  filter_upwards [self_mem_nhdsWithin,
    h.tendsto_slope_zero_right.eventually_const_lt hv] with u hu h'
  rw [zero_add, smul_eq_mul] at h'
  exact sub_pos.mp (pos_of_mul_pos_right h' (inv_nonneg.mpr (le_of_lt hu)))

private lemma better (hr : 1 ≤ r) (hk : r < k) (hk' : k ≤ 3*r) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, F k r [4,2,1] < F k r (triple (2^r+2) u) := by
  have hd := deriv hr (2^r+2) k
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ k from hk)
  rw [Nat.add_comm (r+1), coeff_X_pow_mul, coeff_C_mul] at hd
  have hp := improves hd (mul_pos (by positivity) (Q_pos (by omega)))
  simpa [F, triple, Nat.add_comm (r+1)] using hp

private lemma worse (hr : 1 ≤ r) (hrs : r < s) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, F (s+1) s (triple (2^r+2) u) < F (s+1) s [4,2,1] := by
  have hd := deriv (show 1 ≤ s by omega) (2^r+2) (0+(s+1))
  rw [coeff_X_pow_mul, coeff_C_mul] at hd
  have hp := improves hd.neg (neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) (Q_neg hr hrs)))
  simpa [F, triple] using hp

lemma mass (q u : ℝ) : (triple q u).sum = ([4,2,1] : List ℝ).sum := by
  simp [triple]
  ring

private lemma eventually_pos (q : ℝ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ x ∈ triple q u, 0 < x := by
  have h₁ : Continuous (fun u : ℝ => 4+u) := by fun_prop
  have h₂ : Continuous (fun u : ℝ => 2-q*u) := by fun_prop
  have h₃ : Continuous (fun u : ℝ => 1+(q-1)*u) := by fun_prop
  filter_upwards [
    (h₁.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto.eventually_const_lt
      (show (0:ℝ) < 4+0 by norm_num),
    (h₂.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto.eventually_const_lt
      (show (0:ℝ) < 2-q*0 by norm_num),
    (h₃.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto.eventually_const_lt
      (show (0:ℝ) < 1+(q-1)*0 by norm_num)] with u hu hv hw
  simp [triple, hu, hv, hw]

private lemma eventually_all (hr : 1 ≤ r) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ k, F k r [4,2,1] ≤ F k r (triple (2^r+2) u) := by
  have he : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ k ∈ Finset.Ioc r (3*r),
      F k r [4,2,1] < F k r (triple (2^r+2) u) :=
    (eventually_all_finset _).mpr fun _ hk =>
      better hr (Finset.mem_Ioc.mp hk).1 (Finset.mem_Ioc.mp hk).2
  filter_upwards [he] with u hu
  intro k
  by_cases hl : k ≤ r
  · rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < k.factorial by positivity),
      mass_coeff _ hl, mass_coeff _ hl, mass]
  by_cases hh : k ≤ 3*r
  · exact (hu k (Finset.mem_Ioc.mpr ⟨lt_of_not_ge hl,hh⟩)).le
  rw [degree_bound _ (by simpa using lt_of_not_ge hh),
    degree_bound _ (by simpa [triple] using lt_of_not_ge hh)]

/-- The perturbation parameter can be any sufficiently small positive rational. -/
theorem perturb (hr : 1 ≤ r) (hrs : r < s) :
    ∃ a : ℝ, 0 < a ∧ ∀ u : ℝ, 0 < u → u < a →
      (∀ x ∈ triple (2^r+2) u, 0 < x) ∧
      (∀ k, F k r [4,2,1] ≤ F k r (triple (2^r+2) u)) ∧
      F (s+1) s (triple (2^r+2) u) < F (s+1) s [4,2,1] := by
  have h := (eventually_pos (2^r+2)).and ((eventually_all hr).and (worse hr hrs))
  obtain ⟨a,ha,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact ⟨a,ha,fun _ hu hv => he ⟨hu,hv⟩⟩

end NonNesting

theorem smaller_not_larger {r s : ℕ} (hr : 1 ≤ r) (hrs : r < s) :
    ∃ x y : List ℝ, x.length = 3 ∧ y.length = 3 ∧
      (∀ u ∈ x, 0 < u) ∧ (∀ u ∈ y, 0 < u) ∧ x.sum = y.sum ∧
      (∀ k, F k r x ≤ F k r y) ∧ F (s+1) s y < F (s+1) s x := by
  obtain ⟨a,ha,he⟩ := NonNesting.perturb hr hrs
  obtain ⟨ε,hε,hε'⟩ := exists_rat_btwn ha
  obtain ⟨hy,h,h'⟩ := he ε hε hε'
  exact ⟨[4,2,1], NonNesting.triple (2^r+2) ε, rfl, rfl,
    by norm_num, hy, (NonNesting.mass _ _).symm, h, h'⟩

/-- Appending equal positive coordinates preserves both comparisons.
In degree s+1 all new contributions agree by the equal-mass identity. -/
theorem smaller_not_larger_dim {n r s : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hrs : r < s) :
    ∃ x y : List ℝ, x.length = n ∧ y.length = n ∧
      (∀ u ∈ x, 0 < u) ∧ (∀ u ∈ y, 0 < u) ∧ x.sum = y.sum ∧
      (∀ k, F k r x ≤ F k r y) ∧ F (s+1) s y < F (s+1) s x := by
  induction n, hn using Nat.le_induction with
  | base => exact smaller_not_larger hr hrs
  | succ n _ ih =>
    obtain ⟨x,y,hx,hy,px,py,he,h,h'⟩ := ih
    refine ⟨1::x,1::y,by simp [hx],by simp [hy],by simpa using px,by simpa using py,
      by simp [he],?_,?_⟩
    · intro k
      unfold F
      rw [gen_cons,gen_cons,Polynomial.coeff_mul,Polynomial.coeff_mul]
      exact Finset.sum_le_sum (fun ij _ => mul_le_mul_of_nonneg_left (h _) (P_pos r zero_le_one _))
    · unfold F
      rw [gen_cons,gen_cons,Polynomial.coeff_mul,Polynomial.coeff_mul]
      apply Finset.sum_lt_sum
      · intro ij hij
        apply mul_le_mul_of_nonneg_left _ (P_pos s zero_le_one _)
        have hk := Finset.mem_antidiagonal.mp hij
        change F ij.2 s y ≤ F ij.2 s x
        by_cases hh : ij.2 = s+1
        · rw [hh]
          exact h'.le
        have hjs : ij.2 ≤ s := by omega
        rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < ij.2.factorial by positivity),
          mass_coeff _ hjs,mass_coeff _ hjs,he]
      · refine ⟨(0,s+1),Finset.mem_antidiagonal.mpr (Nat.zero_add _),?_⟩
        exact mul_lt_mul_of_pos_left h' (by simp [coeff_P])

end KL

#print axioms KL.one_not_two
#print axioms KL.smaller_not_larger
#print axioms KL.smaller_not_larger_dim
end
