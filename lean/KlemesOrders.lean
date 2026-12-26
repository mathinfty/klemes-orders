/-
The Klemes orders and sharp sampling. Lean 4.24.0 / Mathlib v4.24.0.
Self-contained project source. No project .olean files are imported.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Fintype.Card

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

/- ======== 02   KLIntegralBasic ======== -/

/-!
# Integral kernels in the original formulation of the L-order

For u > 0 the integrand of the minimum kernel equals t / max u t.
The half-open interval in intervalIntegrable_congr avoids imposing any
spurious continuity at the isolated endpoint u = 0.
-/

noncomputable section
namespace KL
open Set MeasureTheory Filter Topology

structure Kernel (φ : ℝ → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ s → 0 ≤ φ s
  mono : MonotoneOn φ (Ici 0)
  conc : ConcaveOn ℝ (Ici 0) φ
  integrable : ∀ s, 0 ≤ s → IntervalIntegrable (fun u => φ u / u) volume 0 s

def primitive (φ : ℝ → ℝ) (s : ℝ) := ∫ u in (0:ℝ)..s, φ u / u

variable {φ : ℝ → ℝ} {s t : ℝ}

lemma Kernel.ratio_continuous (h : Kernel φ) :
    ContinuousOn (fun u => φ u / u) (Ioi 0) := by
  have hc := h.conc.continuousOn_interior
  rw [interior_Ici] at hc
  exact hc.div continuousOn_id (fun u hu => (show 0 < u from hu).ne')

lemma Kernel.deriv (h : Kernel φ) (hs : 0 < s) :
    HasDerivAt (primitive φ) (φ s / s) s := by
  exact intervalIntegral.integral_hasDerivAt_right (h.integrable s hs.le)
    (h.ratio_continuous.stronglyMeasurableAtFilter isOpen_Ioi s hs)
    (h.ratio_continuous.continuousAt (Ioi_mem_nhds hs))

lemma Kernel.continuous (h : Kernel φ) : ContinuousOn (primitive φ) (Ici 0) := by
  intro u hu
  rcases (show 0 ≤ u from hu).eq_or_lt with he|hp
  · subst u
    have hc := intervalIntegral.continuousOn_primitive_interval'
      (h.integrable 1 zero_le_one) left_mem_uIcc
    rw [uIcc_of_le zero_le_one] at hc
    exact (hc 0 ⟨le_rfl,zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE one_pos)
  exact (h.deriv hp).continuousAt.continuousWithinAt

lemma min_kernel (ht : 0 < t) : Kernel (fun s => min s t) := by
  refine ⟨fun s hs => le_min hs ht.le,fun _ _ _ _ h => min_le_min_right _ h,
    (concaveOn_id (convex_Ici _)).inf (concaveOn_const t (convex_Ici _)), ?_⟩
  intro s hs
  have hc : Continuous (fun u : ℝ => t / max u t) :=
    continuous_const.div (continuous_id'.max continuous_const)
      (fun u => (ht.trans_le (le_max_right u t)).ne')
  have he : EqOn (fun u : ℝ => min u t / u) (fun u : ℝ => t / max u t) (uIoc 0 s) := by
    rw [uIoc_of_le hs]
    intro u hu
    rcases le_total u t with h|h
    · simp [min_eq_left h,max_eq_right h,div_self hu.1.ne',div_self ht.ne']
    simp [min_eq_right h,max_eq_left h]
  exact (intervalIntegrable_congr he).mpr (hc.intervalIntegrable _ _)

private lemma primitive_min_low (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ u in (0:ℝ)..s, min u t / u) = s := by
  calc
    _ = ∫ _ in (0:ℝ)..s, (1:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with u
      rw [uIoc_of_le hs]
      intro hu
      rw [min_eq_left (hu.2.trans hst), div_self hu.1.ne']
    _ = s := by rw [integral_one,sub_zero]

lemma primitive_min (ht : 0 < t) (hs : 0 ≤ s) :
    primitive (fun u => min u t) s = psi t s := by
  unfold primitive psi
  rcases le_or_gt s t with h|h
  · rw [if_pos h]
    exact primitive_min_low hs h
  rw [if_neg h.not_ge]
  have hi := (min_kernel ht).integrable
  have h1 := hi t ht.le
  have h2 := h1.symm.trans (hi s hs)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, primitive_min_low ht.le le_rfl]
  have he : (∫ u in t..s, min u t / u) = t * Real.log (s / t) := by
    calc
      _ = ∫ u in t..s, t * u⁻¹ := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le h.le]
        intro u hu
        change min u t / u = t * u⁻¹
        rw [min_eq_right hu.1, div_eq_mul_inv]
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ht (ht.trans h)]
  rw [he, mul_add, mul_one]

end KL

#print axioms KL.Kernel.continuous
#print axioms KL.Kernel.deriv
#print axioms KL.min_kernel
#print axioms KL.primitive_min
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

/- ======== 04   KLBarrier ======== -/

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

private def slopeTerm (t u : ℝ) := if t < u then Real.log u - Real.log t else 0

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

private def slopeSum (x : List ℝ) (t : ℝ) := (x.map (slopeTerm t)).sum

private lemma Psi_derivTime (x : List ℝ) {t : ℝ} (ht : 0 < t) :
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

private lemma Psi_zero {x : List ℝ} (hx : NN x) : Psi x 0 = 0 := by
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

/- ======== 06   KLIntegralMoves ======== -/

/-!
# The integral kernel order respects the four motions

Only continuity of the primitive is used at zero. On the open parameter
intervals the derivatives are controlled, in order, by nonnegativity,
decreasing ratios, monotonicity and concavity.
-/

noncomputable section
namespace KL
open Set List Filter Topology

def kernelOrder (φ : ℝ → ℝ) (x y : List ℝ) : Prop :=
  (x.map fun u => primitive φ (max u 0)).sum ≤
  (y.map fun u => primitive φ (max u 0)).sum

namespace KernelMove

set_option maxHeartbeats 600000

variable {φ : ℝ → ℝ} {a b c δ : ℝ} {m : ℕ} {B C : ℝ → ℝ}

private def score (φ : ℝ → ℝ) (u : ℝ) := primitive φ (max u 0)

private lemma score_cont (h : Kernel φ) : Continuous (score φ) :=
  h.continuous.comp_continuous (continuous_id'.max continuous_const)
    (fun u => le_max_right u 0)

private lemma score_deriv (h : Kernel φ) (ha : 0 < a) :
    HasDerivAt (score φ) (φ a / a) a := by
  apply (h.deriv ha).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with u hu
  exact congrArg (primitive φ) (max_eq_left (le_of_lt hu))

private lemma endpoints {f : ℝ → ℝ} (hd : 0 ≤ δ) (hc : ContinuousOn f (Icc 0 δ))
    (hh : ∀ t ∈ Ioo (0:ℝ) δ, ∃ v, HasDerivAt f v t ∧ 0 ≤ v) : f 0 ≤ f δ := by
  have hm : MonotoneOn f (Icc 0 δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_,hd,_⟩ := hh t ht
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨v,hv,hv0⟩ := hh t ht
      rw [hv.deriv]
      exact hv0
  exact hm (left_mem_Icc.mpr hd) (right_mem_Icc.mpr hd) hd

private lemma secant (h : Kernel φ) (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) :
    (c-b)*φ a+(b-a)*φ c ≤ (c-a)*φ b := by
  have hh := h.conc.neg.secant_mono_aux1 (show a ∈ Ici 0 from ha)
    (show c ∈ Ici 0 from (ha.trans hab.le).trans hbc.le) hab hbc
  simp only [Pi.neg_apply] at hh
  linarith only [hh]

private lemma ratio_anti (h : Kernel φ) (hb : 0 < b) (hbc : b < c) :
    φ c / c ≤ φ b / b := by
  rw [div_le_div_iff₀ (hb.trans hbc) hb]
  linarith only [secant h le_rfl hb hbc,
    mul_nonneg (sub_nonneg.mpr hbc.le) (h.nonneg 0 le_rfl)]

private lemma first (h : Kernel φ) (hc : 0 ≤ c) (hd : 0 ≤ δ) :
    kernelOrder φ [c] [c+δ] := by
  have hh : score φ (c+0) ≤ score φ (c+δ) := by
    apply endpoints (f := fun t => score φ (c+t)) hd
      ((score_cont h).comp (continuous_const.add continuous_id')).continuousOn
    intro t ht
    have hp := add_pos_of_nonneg_of_pos hc ht.1
    exact ⟨_,(score_deriv h hp).comp t ((hasDerivAt_id' t).const_add c),
      mul_nonneg (div_nonneg (h.nonneg _ hp.le) hp.le) zero_le_one⟩
  simpa [kernelOrder,score] using hh

private lemma second (h : Kernel φ) (hb : 0 ≤ b) (hd : 0 ≤ δ) (hbc : b+δ ≤ c-δ) :
    kernelOrder φ [b,c] [b+δ,c-δ] := by
  let f (t : ℝ) := score φ (b+t)+score φ (c-t)
  have hh : f 0 ≤ f δ := by
    apply endpoints hd
    · exact (((score_cont h).comp (continuous_const.add continuous_id')).add
        ((score_cont h).comp (continuous_const.sub continuous_id'))).continuousOn
    intro t ht
    have hp := add_pos_of_nonneg_of_pos hb ht.1
    have hlt : b+t < c-t := by linarith only [hbc,ht.2]
    have db := (score_deriv h hp).comp t ((hasDerivAt_id' t).const_add b)
    have dc := (score_deriv h (hp.trans hlt)).comp t ((hasDerivAt_id' t).const_sub c)
    exact ⟨_, db.fun_add dc, by linarith only [ratio_anti h hp hlt]⟩
  simpa [f,kernelOrder,score] using hh

private lemma third (h : Kernel φ) (hd : 0 < δ) (hda : δ < a) (hC : C 0 = c)
    (hh : ∀ t ∈ Icc (0:ℝ) δ, a ≤ C t ∧ HasDerivAt C ((m:ℝ)*C t/(a-t)) t) :
    kernelOrder φ (c :: replicate m a) (C δ :: replicate m (a-δ)) := by
  let f (t : ℝ) := score φ (C t)+(m:ℝ)*score φ (a-t)
  have hder (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) :
      HasDerivAt f ((m:ℝ) * (φ (C t)-φ (a-t))/(a-t)) t := by
    have ha : 0 < a-t := sub_pos.mpr (ht.2.trans_lt hda)
    have hc : 0 < C t := (hd.trans hda).trans_le (hh t ht).1
    have d1 := (score_deriv h hc).comp t (hh t ht).2
    have d2 := ((score_deriv h ha).comp t ((hasDerivAt_id' t).const_sub a)).const_mul (m:ℝ)
    apply (d1.fun_add d2).congr_deriv
    field_simp
    ring
  have hx : f 0 ≤ f δ := by
    apply endpoints hd.le (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have ha : 0 < a-t := sub_pos.mpr (ht.2.trans hda)
    have hc := (hh t ht').1
    have hm := h.mono (show a-t ∈ Ici 0 from ha.le)
      (show C t ∈ Ici 0 from (hd.le.trans hda.le).trans hc) ((sub_le_self a ht.1.le).trans hc)
    exact ⟨_,hder t ht',div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hm)) ha.le⟩
  simpa only [f,kernelOrder,score,hC,sub_zero,map_cons,map_replicate,sum_cons,
    sum_replicate,nsmul_eq_mul] using hx

private lemma fourth (h : Kernel φ) (hd : 0 < δ) (hda : δ < a)
    (hB : B 0 = b) (hC : C 0 = c)
    (hh : ∀ t ∈ Icc (0:ℝ) δ, a ≤ B t ∧ B t < C t ∧
      HasDerivAt B ((m:ℝ)*B t*(C t-(a-t))/((a-t)*(C t-B t))) t ∧
      HasDerivAt C (-(m:ℝ)*C t*(B t-(a-t))/((a-t)*(C t-B t))) t) :
    kernelOrder φ (b :: c :: replicate m a) (B δ :: C δ :: replicate m (a-δ)) := by
  let f (t : ℝ) := score φ (B t)+(score φ (C t)+(m:ℝ)*score φ (a-t))
  let diff (x y z : ℝ) := (z-x)*φ y - ((z-y)*φ x + (y-x)*φ z)
  have hder (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) :
      HasDerivAt f ((m:ℝ) * diff (a-t) (B t) (C t) / ((a-t)*(C t-B t))) t := by
    obtain ⟨hb,hbc,hb',hc'⟩ := hh t ht
    have ha : 0 < a-t := sub_pos.mpr (ht.2.trans_lt hda)
    have hb0 : 0 < B t := (hd.trans hda).trans_le hb
    have hc0 : 0 < C t := hb0.trans hbc
    have hsep := sub_pos.mpr hbc
    have d1 := (score_deriv h hb0).comp t hb'
    have d2 := (score_deriv h hc0).comp t hc'
    have d3 := ((score_deriv h ha).comp t ((hasDerivAt_id' t).const_sub a)).const_mul (m:ℝ)
    apply (d1.fun_add (d2.fun_add d3)).congr_deriv
    unfold diff
    field_simp
    ring
  have hx : f 0 ≤ f δ := by
    apply endpoints hd.le (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have ha : 0 < a-t := sub_pos.mpr (ht.2.trans hda)
    obtain ⟨hb,hbc,_⟩ := hh t ht'
    have hlt := (sub_lt_self a ht.1).trans_le hb
    have hdif : 0 ≤ diff (a-t) (B t) (C t) := sub_nonneg.mpr (secant h ha.le hlt hbc)
    exact ⟨_,hder t ht',div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) hdif) (mul_pos ha (sub_pos.mpr hbc)).le⟩
  simpa only [f,kernelOrder,score,hB,hC,sub_zero,map_cons,map_replicate,sum_cons,
    sum_replicate,nsmul_eq_mul] using hx

end KernelMove

open KernelMove in
theorem Kernel.respects {φ : ℝ → ℝ} (h : Kernel φ) : RespectsMoves (kernelOrder φ) := by
  constructor
  · intro _
    exact le_rfl
  · intro x y z hxy hyz
    exact le_trans hxy hyz
  · intro x y z w hxy p q
    change (z.map (score φ)).sum ≤ (w.map (score φ)).sum
    rw [← (p.map _).sum_eq, ← (q.map _).sum_eq]
    exact hxy
  · intro x y w hxy _
    simpa [kernelOrder] using hxy
  · intro x n
    have hc : Continuous (fun v : Fin n → ℝ => ((List.ofFn v).map (score φ)).sum) := by
      simp_rw [List.map_ofFn,List.sum_ofFn]
      exact continuous_finset_sum _ (fun i _ => (score_cont h).comp (continuous_apply i))
    exact isClosed_le (continuous_const (y := (x.map (score φ)).sum)) hc
  · exact first h
  · exact second h
  · intro a c δ m C _ hd hda hC hh
    exact third h hd hda hC hh
  · intro a b c δ m B C _ hd hda hB hC hh
    exact fourth h hd hda hB hC hh

end KL
#print axioms KL.Kernel.respects
end

/- ======== 07   KLGeometry ======== -/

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

/- ======== 08   KLCompact ======== -/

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

/- ======== 09   KLFlow ======== -/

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

/- ======== 10   KLImprove ======== -/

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

/- ======== 11   KLFactor ======== -/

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

/- ======== 12   KLMoves ======== -/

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

/- ======== 13   KLForward ======== -/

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

/- ======== 14   KLLimit ======== -/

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

/- ======== 15   KLReverse ======== -/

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

/- ======== 16   KLTheorem ======== -/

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

/- ======== 17   KLGeneration ======== -/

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

/- ======== 18   KLEquation11 ======== -/

/-!
# The multi-index formulation of the original conjecture

Klemeš, arXiv:0806.2686, p. 7, Definition 1, equation (11).
Each multi-index is a function into Fin (r+1), so every component
is independently chosen from 0,...,r. The only filter on these
functions is equality of the total degree with k.
-/

noncomputable section
namespace KL
open Polynomial List

theorem F_multiindex {n : ℕ} (x : Fin n → ℝ) (k r : ℕ) :
    F k r (ofFn x) =
      ∑ j : Fin n → Fin (r+1) with (∑ i, (j i).val) = k,
        ∏ i, (x i)^(j i).val / ((j i).val.factorial:ℝ) := by
  rw [F_vector]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [Fintype.prod_sum (κ := fun _ : Fin n => Fin (r+1))
    (fun i j => C ((x i)^j.val/(j.val.factorial:ℝ)) * X^j.val)]
  rw [finset_sum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, coeff_C_mul, coeff_X_pow]
  simp [eq_comm]

/-- The equivalence of (4) with (11) and (13), with neither a generating
polynomial nor a project-specific definition in the statement. -/
theorem klemes_explicit {n : ℕ} (x y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (∀ t : ℝ, 0 < t →
      (∑ i, (min (x i) t + t * max (Real.log (x i/t)) 0)) ≤
      (∑ i, (min (y i) t + t * max (Real.log (y i/t)) 0))) ↔
    (∀ k r : ℕ, 1 ≤ k → 1 ≤ r →
      (∑ j : Fin n → Fin (r+1) with (∑ i, (j i).val) = k,
        ∏ i, (x i)^(j i).val / ((j i).val.factorial:ℝ)) ≤
      (∑ j : Fin n → Fin (r+1) with (∑ i, (j i).val) = k,
        ∏ i, (y i)^(j i).val / ((j i).val.factorial:ℝ))) := by
  rw [klemes_equivalence x y hx hy]
  simp only [← F_multiindex, F_vector]

end KL

#print axioms KL.F_multiindex
#print axioms KL.klemes_explicit
end

/- ======== 19   KLIntegral ======== -/

/-!
# Original integral and multi-index definitions

The finite-integral assumption states that the primitive is real-valued,
as required in the original definition. No differentiability is assumed
of the concave nondecreasing function.
-/

noncomputable section
namespace KL
open List Set MeasureTheory

variable {n : ℕ} {x y : Fin n → ℝ} {φ : ℝ → ℝ}

lemma kernel_order_vector (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    kernelOrder φ (ofFn x) (ofFn y) ↔
      (∑ i, primitive φ (x i)) ≤ (∑ i, primitive φ (y i)) := by
  simp only [kernelOrder,map_ofFn,sum_ofFn,Function.comp_apply,
    max_eq_left (hx _),max_eq_left (hy _)]

theorem integral_iff_L (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (∀ φ : ℝ → ℝ, Kernel φ →
      (∑ i, primitive φ (x i)) ≤ (∑ i, primitive φ (y i))) ↔ L (ofFn x) (ofFn y) := by
  constructor
  · intro h t ht
    have hv := h _ (min_kernel ht)
    simp only [Psi,map_ofFn,sum_ofFn,Function.comp_apply]
    simpa only [primitive_min ht (hx _),primitive_min ht (hy _)] using hv
  · intro h φ hφ
    exact (kernel_order_vector hx hy).mp
      (hφ.respects.of_L (nn_vector hx) (nn_vector hy) h (by simp))

/-- Equations (2),(3) versus (11),(13) of arXiv:0806.2686, without
project-specific definitions on either side of the equivalence. -/
theorem klemes_original {n : ℕ} (x y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (∀ φ : ℝ → ℝ, (∀ s, 0 ≤ s → 0 ≤ φ s) → MonotoneOn φ (Ici 0) →
      ConcaveOn ℝ (Ici 0) φ → (∀ s, 0 ≤ s → IntervalIntegrable (fun u => φ u / u) volume 0 s) →
      (∑ i, ∫ u in (0:ℝ)..x i, φ u / u) ≤ (∑ i, ∫ u in (0:ℝ)..y i, φ u / u)) ↔
    (∀ k r : ℕ, 1 ≤ k → 1 ≤ r →
      (∑ j : Fin n → Fin (r+1) with (∑ i, (j i).val) = k,
        ∏ i, (x i)^(j i).val / ((j i).val.factorial:ℝ)) ≤
      (∑ j : Fin n → Fin (r+1) with (∑ i, (j i).val) = k,
        ∏ i, (y i)^(j i).val / ((j i).val.factorial:ℝ))) := by
  rw [← klemes_explicit x y hx hy]
  have hL : L (ofFn x) (ofFn y) ↔
      (∀ t : ℝ, 0 < t →
        (∑ i, (min (x i) t + t * max (Real.log (x i/t)) 0)) ≤
        (∑ i, (min (y i) t + t * max (Real.log (y i/t)) 0))) := by
    unfold L
    exact forall_congr' (fun t => forall_congr' (fun ht => by
      rw [psi_vector hx ht,psi_vector hy ht]))
  rw [← hL,← integral_iff_L hx hy]
  exact ⟨fun h φ hf => h φ hf.nonneg hf.mono hf.conc hf.integrable,
    fun h φ hp hm hc hi => h φ ⟨hp,hm,hc,hi⟩⟩

end KL
#check KL.klemes_original
#print axioms KL.integral_iff_L
#print axioms KL.klemes_original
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

/- ======== 36   KLModeLowerExplicit ======== -/

/-!
# Lower bounds at an exact slope

Round each real maximizing degree up or down, subject to its capacity.
Every integer between the sums of the lower and upper choices can be
realized. Rounding up costs at most an additional factor 1 + t/u at a
positive coordinate u. The final bound is uniform on a compact interval
of positive thresholds.
-/

noncomputable section
namespace KL
open Polynomial
namespace UpperRounding

private def top (r : ℕ) (v : ℝ) : ℕ := min (mode r v + 1) r

private def total (r : ℕ) (y : List ℝ) (t : ℝ) : ℕ :=
  (y.map (fun u => top r (u/t))).sum

private lemma mode_le_top (r : ℕ) (v : ℝ) : mode r v ≤ top r v :=
  le_min (Nat.le_succ _) (mode_le r v)

private lemma modalDegree_le_total (r : ℕ) (y : List ℝ) (t : ℝ) :
    modalDegree r y t ≤ total r y t := by
  induction y with
  | nil => exact le_rfl
  | cons u y ih => exact Nat.add_le_add (mode_le_top _ _) ih

private lemma real_le_top (r : ℕ) (v : ℝ) : (r:ℝ) * min v 1 ≤ (top r v : ℝ) := by
  unfold top mode
  rw [Nat.cast_min, Nat.cast_add, Nat.cast_one]
  exact le_min (Nat.lt_floor_add_one _).le
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (min_le_right _ _))

private lemma real_le_total (r : ℕ) (y : List ℝ) (t : ℝ) :
    (r:ℝ) * modalSlope y t ≤ (total r y t : ℝ) := by
  induction y with
  | nil => simp [total, modalSlope]
  | cons u y ih =>
    change (r:ℝ) * (min (u/t) 1 + modalSlope y t) ≤ ((top r (u/t) + total r y t : ℕ) : ℝ)
    rw [mul_add, Nat.cast_add]
    exact add_le_add (real_le_top _ _) ih

private lemma step_up {r i : ℕ} {v : ℝ} (hv : 0 < v) (hi : i+1 ≤ r) :
    (P r v).coeff i * (r:ℝ)^i ≤
      (1/v) * ((P r v).coeff (i+1) * (r:ℝ)^(i+1)) := by
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  have hyp : 0 < (i:ℝ)+1 := by positivity
  have hcast : (i:ℝ)+1 ≤ r := by exact_mod_cast hi
  have hfac : 0 < (i.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply (mul_le_mul_iff_right₀ hyp).mp
  calc
    _ ≤ (r:ℝ) * ((P r v).coeff i * (r:ℝ)^i) :=
      mul_le_mul_of_nonneg_right hcast (mul_nonneg (P_pos _ hv.le _) (pow_nonneg hr.le _))
    _ = _ := by
      rw [coeff_P, coeff_P, if_pos (show i ≤ r by omega), if_pos hi, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_succ, pow_succ, pow_succ]
      field_simp

private lemma neighbor {r j : ℕ} {v : ℝ} (hv : 0 < v)
    (hlo : mode r v ≤ j) (hhi : j ≤ top r v) :
    (P r v).coeff (mode r v) * (r:ℝ)^(mode r v) ≤
      (1 + 1/v) * ((P r v).coeff j * (r:ℝ)^j) := by
  have hpos : 0 ≤ (P r v).coeff j * (r:ℝ)^j :=
    mul_nonneg (P_pos _ hv.le _) (by positivity)
  obtain ⟨hs,hr⟩ := le_min_iff.mp hhi
  rcases hlo.eq_or_lt with h|h
  · rw [h]
    exact le_mul_of_one_le_left hpos (le_add_of_nonneg_right (by positivity))
  · have heq : j = mode r v + 1 := by omega
    have hstep : (P r v).coeff (mode r v) * (r:ℝ)^(mode r v) ≤
        (1/v) * ((P r v).coeff j * (r:ℝ)^j) := by
      rw [heq] at hr ⊢
      exact step_up hv hr
    exact hstep.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hpos)

private lemma scalar {r j : ℕ} {l t U u : ℝ} (hr : 1 ≤ r) (hl : 0 < l)
    (ht : t ∈ Set.Icc l U) (hu : 0 < u)
    (hlo : mode r (u/t) ≤ j) (hhi : j ≤ top r (u/t)) :
    Real.exp ((r:ℝ) * psi t u / t) ≤
      ((r:ℝ)+1)^4 * ((1+u/l) * (1+U/u)) * ((P r u).coeff j * ((r:ℝ)/t)^j) := by
  have ht0 := hl.trans_le ht.1
  have hv := div_pos hu ht0
  have hm : mode (r-1) (u/t) ≤ mode r (u/t) := by
    simpa only [Nat.sub_add_cancel hr] using (mode_step (r-1) hv.le).1
  have he := mode_term hr hv.le hm le_rfl
  have hb := (exp_P_bounds r hv.le).1
  have hn := neighbor hv hlo hhi
  have hleft : (r:ℝ) * psi t u / t = (r:ℝ) * psi 1 (u/t) := by
    rw [← scaled_psi ht0]
    field_simp
  have hright : (P r (u/t)).coeff j * (r:ℝ)^j = (P r u).coeff j * ((r:ℝ)/t)^j := by
    rw [coeff_P, coeff_P, div_pow, div_pow]
    split <;> ring
  have h1 : 1+u/t ≤ 1+u/l :=
    add_le_add_left (div_le_div_of_nonneg_left hu.le hl ht.1) _
  have h2 : 1+1/(u/t) ≤ 1+U/u := by
    rw [one_div, inv_div]
    exact add_le_add_left (div_le_div_of_nonneg_right ht.2 hu.le) _
  rw [hleft, ← hright]
  refine hb.trans ((mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_)
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hn (by positivity)) (sq_nonneg _)) ?_
  have hcost := mul_le_mul h1 h2 (by positivity) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost
    (pow_nonneg (by positivity : 0 ≤ (r:ℝ)+1) 4))
    (mul_nonneg (P_pos r hv.le j) (pow_nonneg (Nat.cast_nonneg r) j)))
  exact le_of_eq (by ring)

private lemma split {a b c d k : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (hl : a+c ≤ k) (hu : k ≤ b+d) :
    ∃ j i, a ≤ j ∧ j ≤ b ∧ c ≤ i ∧ i ≤ d ∧ k = j+i := by
  refine ⟨max a (k-d), k - max a (k-d), ?_⟩
  omega

private lemma summand {y : List ℝ} {u : ℝ} (hu : 0 ≤ u) (hy : NN y) (r j i : ℕ) :
    (P r u).coeff j * F i r y ≤ F (j+i) r (u :: y) := by
  unfold F
  rw [gen_cons, coeff_mul]
  exact Finset.single_le_sum
    (f := fun p : ℕ × ℕ => (P r u).coeff p.1 * (gen r y).coeff p.2)
    (fun p _ => mul_nonneg (P_pos r hu _) (gen_pos r hy _))
    (Finset.mem_antidiagonal.mpr (show (j,i).1 + (j,i).2 = j+i from rfl))

private lemma aux {y : List ℝ} (hy : ∀ u ∈ y, 0 < u) {l U : ℝ}
    (hl : 0 < l) (hU : l ≤ U) :
    0 < (y.map fun u => (1+u/l)*(1+U/u)).prod ∧
    ∀ t ∈ Set.Icc l U, ∀ k r : ℕ, 1 ≤ r →
      modalDegree r y t ≤ k → k ≤ total r y t →
      Real.exp ((r:ℝ)*Psi y t/t) ≤
        ((r:ℝ)+1)^(4*y.length) * (y.map fun u => (1+u/l)*(1+U/u)).prod *
        (F k r y * ((r:ℝ)/t)^k) := by
  induction y with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    refine ⟨one_pos,fun t _ k r _ _ hhi => ?_⟩
    have hk : k = 0 := Nat.eq_zero_of_le_zero hhi
    simp [hk,Psi,F,gen]
  | cons u y ih =>
    have hu := hy u List.mem_cons_self
    have hy' : ∀ v ∈ y, 0 < v := fun v hv => hy v (List.mem_cons_of_mem _ hv)
    have hnn : NN y := fun v hv => (hy' v hv).le
    have hU0 := hl.trans_le hU
    obtain ⟨hB,h⟩ := ih hy'
    simp only [List.map_cons,List.prod_cons]
    refine ⟨mul_pos (by positivity) hB,?_⟩
    intro t ht k r hr hlo hhi
    have ht0 := hl.trans_le ht.1
    change mode r (u/t) + modalDegree r y t ≤ k at hlo
    change k ≤ top r (u/t) + total r y t at hhi
    obtain ⟨j,i,hj,hj',hi,hi',rfl⟩ := split (mode_le_top _ _)
      (modalDegree_le_total _ _ _) hlo hhi
    have hs := scalar hr hl ht hu hj hj'
    have ht' := h t ht i r hr hi hi'
    rw [psi_cons, mul_add, add_div, Real.exp_add]
    refine (mul_le_mul hs ht' (Real.exp_pos _).le ((Real.exp_pos _).le.trans hs)).trans ?_
    rw [List.length_cons, Nat.mul_succ, pow_add]
    have hcoeff := mul_le_mul_of_nonneg_right (summand hu.le hnn r j i)
      (pow_nonneg (by positivity : 0 ≤ (r:ℝ)/t) (j+i))
    rw [pow_add] at hcoeff ⊢
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcoeff (by positivity))
    exact le_of_eq (by ring)

end UpperRounding

/-- At a slope equal to k/r, the single term of degree k controls the
exponential rate with a uniform loss of order at most (1+r)^(4n). -/
theorem lower_cost_explicit {y : List ℝ} (hy : ∀ u ∈ y, 0 < u) {l U : ℝ}
    (hl : 0 < l) (hU : l ≤ U) :
    0 < (y.map fun u => (1+u/l)*(1+U/u)).prod ∧
    ∀ t ∈ Set.Icc l U, ∀ k r : ℕ, 1 ≤ r →
      (r:ℝ) * modalSlope y t = (k:ℝ) →
      Real.exp ((r:ℝ)*Psi y t/t) ≤
        ((r:ℝ)+1)^(4*y.length) * (y.map fun u => (1+u/l)*(1+U/u)).prod *
        (F k r y * ((r:ℝ)/t)^k) := by
  obtain ⟨hB,h⟩ := UpperRounding.aux hy hl hU
  refine ⟨hB,?_⟩
  intro t ht k r hr he
  have hnn : NN y := fun u hu => (hy u hu).le
  have h₁ := (modalDegree_bounds hnn (hl.trans_le ht.1) r).2
  have h₂ := UpperRounding.real_le_total r y t
  rw [he] at h₁ h₂
  exact h t ht k r hr (Nat.cast_le.mp h₁) (Nat.cast_le.mp h₂)

/-- The version with an unspecified polynomial loss. -/
theorem lower_cost {y : List ℝ} (hy : ∀ u ∈ y, 0 < u) {l U : ℝ}
    (hl : 0 < l) (hU : l ≤ U) :
    ∃ (m : ℕ) (B : ℝ), 0 < B ∧ ∀ t ∈ Set.Icc l U, ∀ k r : ℕ, 1 ≤ r →
      (r:ℝ) * modalSlope y t = (k:ℝ) →
      Real.exp ((r:ℝ)*Psi y t/t) ≤
        ((r:ℝ)+1)^m * B * (F k r y * ((r:ℝ)/t)^k) := by
  exact ⟨4*y.length,(y.map fun u => (1+u/l)*(1+U/u)).prod,lower_cost_explicit hy hl hU⟩

end KL

#print axioms KL.lower_cost_explicit
#print axioms KL.lower_cost
end

/- ======== 37   KLCells ======== -/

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

/- ======== 38   KLUniform ======== -/

/-!
# Uniform coefficient inequalities off the slope of contact

For a strictly positive upper vector, each slope between 1 and the
length is attained by a threshold in a fixed compact interval. Away
from a contact slope the resulting kernel gap is uniformly positive
after normalization. The mode bounds convert it to an exponential
coefficient gap.
-/

noncomputable section
namespace KL
open List Real Filter Set Topology Polynomial

variable {x y : List ℝ} {t l U α : ℝ} {k r : ℕ}

lemma slope_continuous (y : List ℝ) (hl : 0 < l) (U : ℝ) :
    ContinuousOn (modalSlope y) (Icc l U) := by
  induction y with
  | nil => exact continuousOn_const
  | cons u y ih =>
    have hc : ContinuousOn (fun t : ℝ => u/t) (Icc l U) :=
      continuousOn_const.div continuousOn_id (fun _ h => (hl.trans_le h.1).ne')
    exact (hc.inf (continuousOn_const (c := (1:ℝ)))).add ih

lemma slope_small (ht : 0 < t) (h : ∀ u ∈ y, t ≤ u) :
    modalSlope y t = (y.length:ℝ) := by
  induction y with
  | nil => simp [modalSlope]
  | cons u y ih =>
    obtain ⟨hu,hy⟩ := forall_mem_cons.mp h
    change min (u/t) 1 + modalSlope y t = _
    rw [min_eq_right ((one_le_div ht).mpr hu),ih hy,length_cons]
    push_cast
    ring

lemma slope_big (ht : 0 < t) (h : ∀ u ∈ y, u ≤ t) : modalSlope y t = y.sum/t := by
  induction y with
  | nil => simp [modalSlope]
  | cons u y ih =>
    obtain ⟨hu,hy⟩ := forall_mem_cons.mp h
    change min (u/t) 1 + modalSlope y t = _
    rw [min_eq_left ((div_le_one ht).mpr hu),ih hy,sum_cons,add_div]

lemma slope_range (hy : ∀ u ∈ y, 0 < u) (hne : y ≠ []) :
    ∃ l : ℝ, 0 < l ∧ l ≤ y.sum ∧ ∀ a : ℝ, 1 ≤ a → a ≤ (y.length:ℝ) →
       ∃ t ∈ Icc l y.sum, modalSlope y t = a := by
  obtain ⟨v,hv⟩ := exists_mem_of_ne_nil _ hne
  obtain ⟨l,hl,hlo⟩ := Finset.exists_min_image y.toFinset id ⟨v,mem_toFinset.mpr hv⟩
  have hly := List.mem_toFinset.mp hl
  have hl0 := hy _ hly
  have hb : ∀ u ∈ y, u ≤ y.sum := List.single_le_sum (fun u hu => (hy u hu).le)
  have hlu := hb _ hly
  refine ⟨l,hl0,hlu,fun a ha ha' => ?_⟩
  apply intermediate_value_Icc' hlu (slope_continuous y hl0 _)
  rw [slope_small hl0 (fun u hu => hlo u (mem_toFinset.mpr hu)),
    slope_big (hl0.trans_le hlu) hb, div_self (hl0.trans_le hlu).ne']
  exact ⟨ha,ha'⟩

lemma uniform_bound_of_gap {E : Set ℝ} (hE : IsClosed E)
    (h : ∀ t : ℝ, 0 < t → modalSlope y t ∈ E → Psi x t < Psi y t)
    (hl : 0 < l) (U : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc l U, modalSlope y t ∈ E →
      δ ≤ (Psi y t - Psi x t)/t := by
  let A := Icc l U ∩ modalSlope y ⁻¹' E
  have hA : IsCompact A := isCompact_Icc.of_isClosed_subset
    ((slope_continuous y hl U).preimage_isClosed_of_isClosed isClosed_Icc hE) inter_subset_left
  have hp : A ⊆ Ioi (0:ℝ) := fun t ht => hl.trans_le ht.1.1
  by_cases hne : A.Nonempty
  · obtain ⟨u,hu,hmin⟩ := hA.exists_isMinOn hne ((Cell.G_continuousOn x y).mono hp)
    exact ⟨Cell.G x y u,div_pos (sub_pos.mpr (h u (hp hu) hu.2)) (hp hu),
      fun t ht hte => hmin (show t ∈ A from ⟨ht,hte⟩)⟩
  exact ⟨1,one_pos,fun t ht hte => False.elim (hne ⟨t,ht,hte⟩)⟩

lemma exponential_beats_cost {δ B : ℝ} (hδ : 0 < δ) (hB : 0 < B) (m : ℕ) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → 1 ≤ r → ((r:ℝ)+1)^m * B ≤ exp ((r:ℝ)*δ) := by
  have hr : Tendsto (fun r : ℕ => (r:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hfrac : Tendsto (fun r : ℕ => log ((r:ℝ)+1) / (r:ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℕ => log (r:ℝ) / (r:ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hr
    have h2 := Real.tendsto_log_nat_add_one_sub_log.div_atTop hr
    simpa only [← add_div,sub_add_cancel,add_zero] using h2.add h1
  have hlog : Tendsto (fun r : ℕ => log (((r:ℝ)+1)^m * B) / r) atTop (𝓝 0) := by
    have hB' := (tendsto_const_nhds (x := log B)).div_atTop hr
    have h := (hfrac.const_mul (m:ℝ)).add hB'
    simp only [mul_zero,zero_add] at h
    apply h.congr'
    filter_upwards with r
    rw [log_mul (by positivity) hB.ne',log_pow,add_div,mul_div_assoc]
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hlog.eventually_lt_const hδ)
  refine ⟨R,fun r hr hr1 => ?_⟩
  rw [← Real.log_le_iff_le_exp (by positivity), mul_comm (r:ℝ)]
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hr1)).mp (hR r hr)).le

lemma term_upper (hx : NN x) (ht : 0 < t) (hr : 1 ≤ r) (k : ℕ) :
    F k r x * ((r:ℝ)/t)^k ≤ exp ((r:ℝ)*Psi x t/t) := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  refine (coefficient_term_le_eval hx r k (by positivity)).trans ?_
  apply (log_le_iff_le_exp (eval_gen_pos hx r (by positivity))).mp
  have h := normalizedLog_le hx ht hr
  unfold normalizedLog at h
  field_simp at h ⊢
  linarith

lemma compare_exp {ε δ : ℝ}
    (hδ : δ ≤ (Psi y t - Psi x t)/t)
    (hk : ε * k ≤ (r:ℝ)*(δ/2)) :
    exp ((r:ℝ)*(δ/2)) * (exp (ε*k) * exp ((r:ℝ)*Psi x t/t)) ≤ exp ((r:ℝ)*Psi y t/t) := by
  rw [← exp_add,← exp_add,exp_le_exp]
  have h := mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg (α := ℝ) r)
  rw [sub_div, mul_sub,← mul_div_assoc,← mul_div_assoc] at h
  linarith only [hk,h]

/-- All sufficiently large orders away from the prescribed slope
satisfy a uniform comparison even after a small scaling of x. -/
theorem off_contact_of_gap (hx : NN x) (hy : ∀ u ∈ y, 0 < u)
    (hx0 : 0 < x.length) (hxy : x.length ≤ y.length)
    {E : Set ℝ} (hE : IsClosed E)
    (h : ∀ t : ℝ, 0 < t → modalSlope y t ∈ E → Psi x t < Psi y t) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ R : ℕ, ∀ k r : ℕ, R ≤ r → 1 ≤ r → r ≤ k →
      k ≤ x.length*r → (k:ℝ)/r ∈ E → exp (ε*k) * F k r x ≤ F k r y := by
  obtain ⟨l,hl,hly,hm⟩ := slope_range hy (length_pos_iff.mp (hx0.trans_le hxy))
  obtain ⟨δ,hδ,hgap⟩ := uniform_bound_of_gap hE h hl y.sum
  obtain ⟨m,B,hB,hlo⟩ := lower_cost hy hl hly
  obtain ⟨R,hR⟩ := exponential_beats_cost (half_pos hδ) hB m
  let ε := δ/2/(x.length:ℝ)
  have hx0 : 0 < (x.length:ℝ) := Nat.cast_pos.mpr hx0
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he,R,?_⟩
  intro k r hrR hr hrk hkr hev
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hk : (k:ℝ) ≤ (x.length:ℝ)*r := by exact_mod_cast hkr
  have hky := hk.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hxy) hr0.le)
  obtain ⟨t,ht,ht'⟩ := hm ((k:ℝ)/r) ((one_le_div hr0).mpr (Nat.cast_le.mpr hrk))
    ((div_le_iff₀ hr0).mpr hky)
  have ht0 := hl.trans_le ht.1
  have hscale : ε * k ≤ (r:ℝ)*(δ/2) := by
    refine (mul_le_mul_of_nonneg_left hk he.le).trans ?_
    unfold ε
    rw [← mul_assoc, div_mul_cancel₀ _ hx0.ne',mul_comm]
  have hg := hgap t ht (ht'.symm ▸ hev)
  have hcost := hR r hrR hr
  have hupper := term_upper hx ht0 hr k
  have hlower := hlo t ht k r hr (by rw [ht',mul_div_cancel₀ _ hr0.ne'])
  have hm1 := mul_le_mul_of_nonneg_left hupper (Real.exp_pos (ε*k)).le
  have hpow : 0 < ((r:ℝ)/t)^k := by positivity
  have hm2 := mul_le_mul hcost hm1
    (mul_nonneg (Real.exp_pos _).le (mul_nonneg (gen_pos _ hx _) hpow.le)) (exp_pos _).le
  rw [← mul_assoc (exp (ε*k))] at hm2
  have hf := hm2.trans ((compare_exp hg hscale).trans hlower)
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_left hf (by positivity)) hpow

theorem Touch.off_contact (h : Touch x y α) (hxy : x.length ≤ y.length)
    {E : Set ℝ} (hE : IsClosed E) (ha : α ∉ E) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ R : ℕ, ∀ k r : ℕ, R ≤ r → 1 ≤ r → r ≤ k →
      k ≤ x.length*r → (k:ℝ)/r ∈ E → exp (ε*k) * F k r x ≤ F k r y :=
  off_contact_of_gap h.nn h.positive h.nonempty hxy hE
    (fun t ht hm => h.gap t ht (fun he => ha (he ▸ hm)))

end KL
#print axioms KL.Touch.off_contact
end

/- ======== 39   KLTestSet ======== -/

/-!
# Which tests determine the order?

There are three requirements: a total-mass test, arbitrarily large
orders approaching slope two from below (equality allowed), and
asymptotic density of the slopes strictly between two and n.
-/

noncomputable section
namespace KL
open List Real Set

def Samples (D : ℕ → ℕ → Prop) (x y : List ℝ) : Prop :=
  ∀ k r : ℕ, 1 ≤ k → 1 ≤ r → D k r → F k r x ≤ F k r y

def Determines (n : ℕ) (D : ℕ → ℕ → Prop) : Prop :=
  ∀ x y : List ℝ, x.length ≤ n → y.length ≤ n → NN x → NN y → Samples D x y → L x y

def MassTest (D : ℕ → ℕ → Prop) : Prop := ∃ k r : ℕ, 1 ≤ k ∧ k ≤ r ∧ D k r

def LimitAt (q : ℝ) (D : ℕ → ℕ → Prop) : Prop :=
  ∀ a : ℝ, 0 < a → a < q → ∀ N : ℕ, ∃ k r : ℕ, N ≤ r ∧
    a * r < (k:ℝ) ∧ (k:ℝ) ≤ q*r ∧ D k r

def AboveTests (q : ℝ) (n : ℕ) (D : ℕ → ℕ → Prop) : Prop :=
  ∀ a b : ℝ, q < a → a < b → b ≤ (n:ℝ) → ∀ N : ℕ, ∃ k r : ℕ,
    N ≤ r ∧ a * r < (k:ℝ) ∧ (k:ℝ) < b * r ∧ D k r

abbrev TwoLimit := LimitAt 2
abbrev InteriorTests := AboveTests 2

variable {x y : List ℝ} {n : ℕ} {D : ℕ → ℕ → Prop}

/-- Under the mass inequality, a failed kernel test occurs at or below
the second largest coordinate. This also proves that at least two
positive coordinates are present. -/
lemma two_large (hx : NN x) (hy : NN y) (hs : x.sum ≤ y.sum) (hbad : ¬ L x y) :
    ∃ t : ℝ, 0 < t ∧ Psi y t < Psi x t ∧ 2 ≤ modalSlope x t ∧
      (∀ r : ℕ, 2*r ≤ modalDegree r x t) := by
  have hn : x ≠ [] := by
    rintro rfl
    exact hbad (fun t ht => by simpa [show Psi [] t = 0 by simp [Psi]] using Psi_nonneg hy ht)
  obtain ⟨c,w,hp,hc⟩ := largest hn
  obtain ⟨a,ha,_,hm⟩ :=
    peak (x := 0 :: w) (fun _ => True) ⟨0,mem_cons_self,trivial⟩
  have ha0 := hm 0 mem_cons_self trivial
  have hlow : ¬ ∀ t : ℝ, 0 < t → t ≤ a → Psi (c :: w) t ≤ Psi y t := by
    intro h
    have hL := barrier (hx.perm hp) hy ha0 (M := y.sum) (List.single_le_sum hy)
      (hp.sum_eq.ge.trans hs) h (at_most_one _ (fun u hu _ =>
        hm u (mem_cons_of_mem _ hu) trivial))
    exact hbad (hL.perm hp.symm (.refl _))
  push_neg at hlow
  obtain ⟨t,ht,hta,hgap⟩ := hlow
  have haw : a ∈ w := (mem_cons.mp ha).resolve_left (ht.trans_le hta).ne'
  have htc := hta.trans (hc a haw)
  have hq := hp.trans ((perm_cons_erase haw).cons c)
  refine ⟨t,ht,by rwa [psi_perm hp],?_,?_⟩
  · have hsum := (hq.map (fun u => min (u/t) 1)).sum_eq
    unfold modalSlope
    rw [hsum,map_cons,map_cons,sum_cons,sum_cons,min_eq_right ((one_le_div ht).mpr htc),
      min_eq_right ((one_le_div ht).mpr hta)]
    have hw := (nn_cons.mp (nn_cons.mp (hx.perm hq)).2).2
    have h0 : 0 ≤ ((w.erase a).map (fun u => min (u/t) 1)).sum := by
      apply List.sum_nonneg
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
      exact le_min (div_nonneg (hw u hu) ht.le) zero_le_one
    linarith only [h0]
  · intro r
    have hsum := (hq.map (fun u => mode r (u/t))).sum_eq
    unfold modalDegree
    rw [hsum,map_cons,map_cons,sum_cons,sum_cons]
    simp [mode,min_eq_right ((one_le_div ht).mpr htc),min_eq_right ((one_le_div ht).mpr hta)]
    omega

/-- A violated threshold with at least q saturated coordinates is
detected by tests approaching q from the left and dense above q. -/
lemma detect_threshold {q t : ℝ} (h₂ : LimitAt q D) (hd : AboveTests q n D)
    (hxn : x.length ≤ n) (hx : NN x) (hy : NN y)
    (htest : Samples D x y) (ht : 0 < t) (hgap : Psi y t < Psi x t)
    (hslope : q ≤ modalSlope x t)
    (hdeg : ∀ r : ℕ, q * r ≤ (modalDegree r x t : ℝ)) : False := by
  obtain ⟨z,hz,hzx⟩ := exists_between hgap
  have hp : ∃ u ∈ x, 0 < u := by
    by_contra! h
    have h0 := List.sum_eq_zero (l := x) (fun u hu => le_antisymm (h u hu) (hx u hu))
    exact ((Psi_nonneg hy ht).trans_lt (hgap.trans_le (Psi_sumBound x ht))).ne' h0
  obtain ⟨c,hc,S,hS⟩ := separation_cross hx ht hzx (2*x.length) (modalCost_pos hx ht)
  have fail (k r s : ℕ) (hk : 1 ≤ k) (hr : D k r) (hs : S ≤ s)
      (hsp : 1 ≤ s) (hsr : s ≤ r) (hscale : (r:ℝ) * Psi y t ≤ (s:ℝ) * z)
      (hlo : modalDegree (s-1) x t ≤ k) (hhi : k ≤ modalDegree s x t) : False := by
    have hsep := hS s hs hsp r (hsp.trans hsr) y hy hscale
    have hlt := transfer_gap hx hy ht hc hsp hsr hlo hhi hsep
    exact hlt.not_ge ((htest k r hk (hsp.trans hsr) hr).trans
      (le_mul_of_one_le_left (gen_pos r hy k) (Real.one_le_exp (by positivity))))
  rcases hslope.eq_or_lt with he|hlt
  · obtain ⟨a,ha,ha',h⟩ := slope_bridge hx ht hp (Psi_nonneg hy ht) hz
    obtain ⟨R,hR⟩ := h S
    obtain ⟨k,r,hr,hka,hkb,hD⟩ := h₂ a ha (ha'.trans_eq he.symm) R
    have hk : 1 ≤ k := Nat.cast_pos (α := ℝ) |>.mp
      ((mul_nonneg ha.le (Nat.cast_nonneg r)).trans_lt hka)
    have hbound : k ≤ modalDegree r x t := by exact_mod_cast hkb.trans (hdeg r)
    obtain ⟨s,hs',hs₁,hsr,hm',hlo,hhi⟩ := hR k r hr hka hbound
    exact fail k r s hk hD hs' hs₁ hsr hm' hlo hhi
  · obtain ⟨a,b,ha,h2a,hab,hb,h⟩ := slope_window_above hx ht hp (Psi_nonneg hy ht) hz hlt
    obtain ⟨R,hR⟩ := h S
    obtain ⟨k,r,hr,hka,hkb,hD⟩ := hd a b h2a hab (hb.trans (Nat.cast_le.mpr hxn)) R
    have hk : 1 ≤ k := Nat.cast_pos (α := ℝ) |>.mp
      ((mul_nonneg ha.le (Nat.cast_nonneg r)).trans_lt hka)
    obtain ⟨s,hs',hs₁,hsr,hm',hlo,hhi⟩ := hR k r hr hka hkb
    exact fail k r s hk hD hs' hs₁ hsr hm' hlo hhi

/-- The three requirements are sufficient, even for different list lengths. -/
theorem determines_of_tests (hm : MassTest D) (h₂ : TwoLimit D)
    (hd : InteriorTests n D) : Determines n D := by
  intro x y hxn _ hx hy htest
  obtain ⟨k₀,r₀,hk₀,hkr₀,hm₀⟩ := hm
  have hs := (mass_comparison hx hy hk₀ hkr₀).mp (htest _ _ hk₀ (hk₀.trans hkr₀) hm₀)
  by_contra hn
  obtain ⟨t,ht,hgap,hslope,hdeg⟩ := two_large hx hy hs hn
  apply detect_threshold h₂ hd hxn hx hy htest ht hgap hslope
  intro r
  exact_mod_cast hdeg r

/-- A missing neighborhood of a contact slope cannot be repaired by
adding finitely many tests, whatever their degrees. -/
theorem Touch.counter {α : ℝ} (h : Touch x y α) (hxy : x.length ≤ y.length)
    {E : Set ℝ} (hE : IsClosed E) (ha : α ∉ E)
    (N : ℕ) (hD : ∀ k r : ℕ, N ≤ r → 1 ≤ r → r ≤ k → k ≤ x.length*r →
      D k r → (k:ℝ)/r ∈ E) :
    ∃ c : ℝ, 1 < c ∧ ¬ L (scale c x) y ∧ Samples D (scale c x) y := by
  obtain ⟨ε,he,R,hR⟩ := h.off_contact hxy hE ha
  have h1 : 1 < exp ε := by simpa only [exp_zero] using Real.exp_lt_exp.mpr he
  obtain ⟨c,hc,hce,hs,hsmall⟩ := h.small_scale (max N R) h1
  have h0 := zero_lt_one.trans hc
  refine ⟨c,hc,h.scale_fails hc,?_⟩
  intro k r hk hr hkr
  rcases le_or_gt k r with hle|hlt
  · exact (mass_comparison (scale_nn h.nn h0.le) h.nnY hk hle).mpr hs
  rcases le_or_gt k (x.length*r) with htop|habove
  · rcases lt_or_ge r (max N R) with hfin|hlarge
    · exact hsmall k r hk hr hfin htop
    obtain ⟨hrN,hrR⟩ := max_le_iff.mp hlarge
    have hcheck := hR k r hrR hr hlt.le htop (hD k r hrN hr hlt.le htop hkr)
    rw [scale_F]
    rw [mul_comm ε,Real.exp_nat_mul] at hcheck
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le hce k) (gen_pos r h.nn k)).trans hcheck
  · rw [degree_bound _ (show (scale c x).length * r < k by simpa [scale] using habove)]
    exact gen_pos r h.nnY k

theorem Determines.mass (h : Determines n D) (hn : 1 ≤ n) : MassTest D := by
  by_contra hn'
  have hx : NN [1] := by simp
  have hy : NN [] := nn_nil
  have ht : Samples D [1] [] := by
    intro k r hk hr hD
    have hgt : r < k := lt_of_not_ge fun hkr => hn' ⟨k,r,hk,hkr,hD⟩
    rw [degree_bound [1] (by simpa using hgt)]
    exact gen_pos r hy k
  have hs := (h [1] [] hn (Nat.zero_le _) hx hy ht).sum_le hx hy
  norm_num at hs

lemma Determines.no_miss {α : ℝ} (h : Determines n D) (htouch : Touch x y α)
    (hxy : x.length ≤ y.length) (hyn : y.length ≤ n)
    {E : Set ℝ} (hE : IsClosed E) (ha : α ∉ E)
    (N : ℕ) (hD : ∀ k r : ℕ, N ≤ r → 1 ≤ r → r ≤ k → k ≤ x.length*r →
      D k r → (k:ℝ)/r ∈ E) : False := by
  obtain ⟨c,hc,hbad,hS⟩ := htouch.counter hxy hE ha N hD
  have hlen : (scale c x).length ≤ n := by simpa [scale] using hxy.trans hyn
  exact hbad (h _ _ hlen hyn (scale_nn htouch.nn (zero_le_one.trans hc.le)) htouch.nnY hS)

/-- The bounded-length and exact-dimension formulations are equivalent. -/
theorem determines_iff_dim :
    Determines n D ↔ ∀ x y : List ℝ, x.length = n → y.length = n → NN x → NN y →
      (L x y ↔ Samples D x y) := by
  constructor
  · intro h x y hx hy hx0 hy0
    exact ⟨fun hL k r _ hr _ => FOrder_of_L hx0 hy0 hL r hr k,h x y hx.le hy.le hx0 hy0⟩
  intro h x y hx hy hx0 hy0 hS
  let X := x ++ replicate (n-x.length) (0:ℝ)
  let Y := y ++ replicate (n-y.length) (0:ℝ)
  have hx' : X.length = n := by simp [X,Nat.add_sub_of_le hx]
  have hy' : Y.length = n := by simp [Y,Nat.add_sub_of_le hy]
  have hs' : Samples D X Y := by
    intro k r hk hr hd
    simpa only [X,Y,append_zero_F] using hS k r hk hr hd
  have hL := (h X Y hx' hy' (nn_append.mpr ⟨hx0,NN.repl le_rfl _⟩)
    (nn_append.mpr ⟨hy0,NN.repl le_rfl _⟩)).mpr hs'
  intro t ht
  simpa only [X,Y,append_zero_L _ _ t ht] using hL t ht

end KL
#print axioms KL.determines_of_tests
#print axioms KL.Determines.no_miss
end

/- ======== 40   KLTouchPsi ======== -/

/-!
# Two elementary comparisons with complementary equality sets

The pair (2,2) is replaced by (4,1). It gives equality precisely below
the threshold 1. The tail (1,u,...,u) is then replaced by its mean v,
giving equality precisely above 1.
-/

noncomputable section
namespace KL.TouchAux
open Real List

variable {t u v : ℝ} {m : ℕ}

private lemma log_four : log 4 = 2 * log 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat]

lemma pair_eq (ht : 0 < t) (h : t ≤ 1) :
    psi t 2 + psi t 2 = psi t 4 + psi t 1 := by
  rw [psi_log ht (show t ≤ 2 by linarith), psi_log ht (show t ≤ 4 by linarith),
    psi_log ht h, log_one, log_four]
  ring

private lemma pair_gap_small (h : 1 < t) (h' : t ≤ 2) :
    psi t 2 + psi t 2 < psi t 4 + psi t 1 := by
  have ht := zero_lt_one.trans h
  have hs := log_lt_sub_one_of_pos (div_pos one_pos ht)
    (show (1:ℝ)/t ≠ 1 from ((div_lt_one ht).mpr h).ne)
  rw [log_div one_ne_zero ht.ne', log_one] at hs
  have hh := mul_lt_mul_of_pos_left hs ht
  rw [mul_sub t (1/t), mul_div_cancel₀ _ ht.ne'] at hh
  rw [psi_log ht h', psi_log ht (show t ≤ 4 by linarith), log_four,
    show psi t 1 = 1 by simp [psi,h.le]]
  linarith only [hh]

lemma pair_gap (h : 1 < t) :
    psi t 2 + psi t 2 < psi t 4 + psi t 1 := by
  rcases le_or_gt t 2 with h2 | h2
  · exact pair_gap_small h h2
  have hs := pair_gap_small (show (1:ℝ) < 2 by norm_num) le_rfl
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hs ?_)
  · simp [psi, h2.le]
  · exact add_le_add (psi_mono_time _ (by norm_num) h2.le)
      (psi_mono_time _ (by norm_num) h2.le)

lemma pair_le (ht : 0 < t) :
    psi t 2 + psi t 2 ≤ psi t 4 + psi t 1 :=
  (le_or_gt t 1).elim (fun h => (pair_eq ht h).le) (fun h => (pair_gap h).le)

private lemma tangent (ht : 0 < t) (hv : t ≤ v) :
    psi t u ≤ t * (u/v + log v - log t) := by
  have hv0 := ht.trans_le hv
  rcases le_or_gt t u with hu | hu
  · have hu0 := ht.trans_le hu
    have h := log_le_sub_one_of_pos (div_pos hu0 hv0)
    rw [log_div hu0.ne' hv0.ne'] at h
    rw [psi_log ht hu]
    exact mul_le_mul_of_nonneg_left (by linarith only [h]) ht.le
  · have h := log_le_sub_one_of_pos (div_pos ht hv0)
    rw [log_div ht.ne' hv0.ne'] at h
    have hmul := mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr ((div_le_one hv0).mpr hv))
    rw [psi, if_pos hu.le]
    have he : u * (t/v) = t * (u/v) := by ring
    linarith only [hmul, he, mul_le_mul_of_nonneg_left h ht.le]

private lemma tangent_strict (ht : 0 < t) (hv : t ≤ v) (hv1 : v < 1) :
    psi t 1 < t * (1/v + log v - log t) := by
  have hv0 := ht.trans_le hv
  have h := log_lt_sub_one_of_pos (div_pos one_pos hv0)
    ((one_lt_div hv0).mpr hv1).ne'
  rw [log_div one_ne_zero hv0.ne'] at h
  rw [psi_log ht (hv.trans hv1.le)]
  exact mul_lt_mul_of_pos_left (by linarith only [h]) ht

lemma tail_gap (ht : 0 < t) (ht1 : t < 1) (hv1 : v < 1)
    (hs : 1 + (m:ℝ)*u = ((m:ℝ)+1)*v) :
    psi t 1 + (m:ℝ) * psi t u < ((m:ℝ)+1) * psi t v := by
  rcases le_or_gt v t with hv | hv
  · rw [show psi t v = v by simp [psi,hv], ← hs]
    exact add_lt_add_of_lt_of_le (psi_lt ht ht1)
      (mul_le_mul_of_nonneg_left (psi_le ht) (Nat.cast_nonneg _))
  · refine lt_of_lt_of_eq
      (add_lt_add_of_lt_of_le (tangent_strict ht hv.le hv1)
        (mul_le_mul_of_nonneg_left (tangent (u := u) ht hv.le) (Nat.cast_nonneg m))) ?_
    have hv0 := ht.trans hv
    rw [psi_log ht hv.le]
    field_simp
    linear_combination hs

lemma tail_eq (ht : 1 ≤ t) (hu : u < 1) (hv1 : v < 1)
    (hs : 1 + (m:ℝ)*u = ((m:ℝ)+1)*v) :
    psi t 1 + (m:ℝ) * psi t u = ((m:ℝ)+1) * psi t v := by
  simpa only [psi, if_pos ht, if_pos (hu.le.trans ht), if_pos (hv1.le.trans ht)] using hs

lemma tail_order (hu : u < 1) (hv1 : v < 1)
    (hs : 1 + (m:ℝ)*u = ((m:ℝ)+1)*v) :
    L (1 :: replicate m u) (replicate (m+1) v) := by
  intro t ht
  rw [psi_cons, psi_repl, psi_repl, Nat.cast_add, Nat.cast_one]
  rcases le_or_gt 1 t with h | h
  · exact (tail_eq h hu hv1 hs).le
  · exact (tail_gap ht h hv1 hs).le

lemma product_gap (hu : 0 < u) (huv : u < v) (hv1 : v < 1)
    (hs : 1 + (m:ℝ)*u = ((m:ℝ)+1)*v) : u^m < v^(m+1) := by
  have hv := hu.trans huv
  have h := tail_gap hu (huv.trans hv1) hv1 hs
  rw [psi_log hu (huv.trans hv1).le, psi_log hu le_rfl, psi_log hu huv.le, log_one] at h
  rw [← log_lt_log_iff (pow_pos hu m) (pow_pos hv (m+1)), log_pow, log_pow,
    Nat.cast_add, Nat.cast_one]
  apply (mul_lt_mul_iff_right₀ hu).mp
  linarith only [h]

end KL.TouchAux
end

/- ======== 41   KLTouchCoeff ======== -/

/-!
# Strict comparison of all the finite coefficients of a touching pair
-/

noncomputable section
namespace KL
open Polynomial List

lemma F_top (x : List ℝ) (r : ℕ) :
    F (x.length*r) r x = x.prod^r / (r.factorial:ℝ)^x.length := by
  have hd : ∀ p ∈ x.map (P r), natDegree p ≤ r := by
    intro p hp
    obtain ⟨u,_,rfl⟩ := mem_map.mp hp
    exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      rw [coeff_P, if_neg (not_le.mpr hk)]
  have hc := coeff_list_prod_of_natDegree_le _ _ hd
  rw [length_map, map_map] at hc
  rw [F, gen, hc]
  clear hc hd
  induction x with
  | nil => simp
  | cons u x ih =>
    rw [map_cons, prod_cons, prod_cons, length_cons, ih, Function.comp_apply, coeff_P,
      if_pos le_rfl, mul_pow, pow_succ]
    ring

lemma F_pos {x : List ℝ} (hx : ∀ u ∈ x, 0 < u) {k r : ℕ} (hk : k ≤ x.length*r) :
    0 < F k r x := by
  induction x generalizing k with
  | nil =>
    have h : k = 0 := by simpa using hk
    rw [h,F_zero]
    exact one_pos
  | cons u x ih =>
    obtain ⟨hu,hx⟩ := List.forall_mem_cons.mp hx
    rw [length_cons, Nat.succ_mul] at hk
    let i := min k r
    have hi : i ≤ r := min_le_right _ _
    have hj : k-i ≤ x.length*r := by unfold i; omega
    have hp : 0 < (P r u).coeff i := by
      rw [coeff_P, if_pos hi]
      positivity
    have hn : NN x := fun v hv => (hx v hv).le
    rw [F, gen_cons, coeff_mul]
    refine lt_of_lt_of_le (mul_pos hp (ih hx hj)) ?_
    exact Finset.single_le_sum
      (f := fun p : ℕ × ℕ => (P r u).coeff p.1 * (gen r x).coeff p.2)
      (fun p _ => mul_nonneg (P_pos r hu.le _) (gen_pos r hn _))
      (Finset.mem_antidiagonal.mpr (show (i,k-i).1 + (i,k-i).2 = k from
        Nat.add_sub_of_le (min_le_left _ _)))

namespace TouchAux

private def symTerm (r i j : ℕ) (a b : ℝ) : ℝ :=
  (P r a).coeff i * (P r b).coeff j + (P r b).coeff i * (P r a).coeff j

private lemma sym_sum (r k : ℕ) (a b : ℝ) :
    2 * F k r [a,b] =
      ∑ p ∈ Finset.antidiagonal k, symTerm r p.1 p.2 a b := by
  simp only [F, gen_cons, show gen r [] = 1 by simp [gen], mul_one,
    symTerm, Finset.sum_add_distrib, ← coeff_mul, two_mul]
  rw [mul_comm (P r b)]

private lemma sym_difference {r i j : ℕ} (hi : i ≤ r) (hj : j ≤ r) :
    symTerm r i j 4 1 - symTerm r i j 2 2 =
      ((2:ℝ)^i - 2^j)^2 / ((i.factorial:ℝ) * j.factorial) := by
  simp only [symTerm, coeff_P, if_pos hi, if_pos hj, one_pow,
    show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
  rw [Nat.mul_comm 2 i, Nat.mul_comm 2 j, pow_mul, pow_mul]
  ring

lemma pair_strict {r k : ℕ} (hk : 1 ≤ k) (hkr : k < 2*r) :
    F k r [2,2] < F k r [4,1] := by
  rw [← mul_lt_mul_iff_right₀ (show (0:ℝ) < 2 by norm_num), sym_sum, sym_sum]
  apply Finset.sum_lt_sum
  · rintro ⟨i,j⟩ _
    change symTerm r i j 2 2 ≤ symTerm r i j 4 1
    by_cases hi : i ≤ r
    · by_cases hj : j ≤ r
      · rw [← sub_nonneg, sym_difference hi hj]
        positivity
      · simp [symTerm,coeff_P,hj]
    · simp [symTerm,coeff_P,hi]
  · let i := k-r
    let j := min k r
    have hi : i ≤ r := by unfold i; omega
    have hj : j ≤ r := min_le_right _ _
    have hij : i < j := by unfold i j; omega
    refine ⟨(i,j),Finset.mem_antidiagonal.mpr (show i+j=k by unfold i j; omega),?_⟩
    change symTerm r i j 2 2 < symTerm r i j 4 1
    rw [← sub_pos, sym_difference hi hj]
    have hn := sub_ne_zero.mpr (pow_lt_pow_right₀ (show (1:ℝ) < 2 by norm_num) hij).ne
    exact div_pos (sq_pos_of_ne_zero hn) (by positivity)

private lemma strict_extend {x y w : List ℝ} (h : FOrder x y) (hw : ∀ u ∈ w, 0 < u)
    {i j k r : ℕ} (hr : 1 ≤ r) (hi : F i r x < F i r y)
    (hj : j ≤ w.length*r) (he : i+j=k) :
    F k r (x++w) < F k r (y++w) := by
  simp only [F, gen_append, coeff_mul]
  refine Finset.sum_lt_sum (fun p _ => mul_le_mul_of_nonneg_right (h r hr p.1)
    (gen_pos r (fun u hu => (hw u hu).le : NN w) p.2)) ?_
  exact ⟨(i,j), Finset.mem_antidiagonal.mpr he, mul_lt_mul_of_pos_right hi (F_pos hw hj)⟩

lemma pair_order : FOrder [2,2] [4,1] := by
  apply FOrder_of_L (by norm_num) (by norm_num)
  intro t ht
  simpa only [psi_cons, show Psi [] t = 0 by simp [Psi], add_zero] using pair_le ht

lemma strict_below {w : List ℝ} (hw : ∀ u ∈ w, 0 < u) {k r : ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hkr : k < (w.length+2)*r) :
    F k r (2 :: 2 :: w) < F k r (4 :: 1 :: w) := by
  let i := min k (2*r-1)
  have hi : 1 ≤ i := by unfold i; omega
  have hi' : i < 2*r := by unfold i; omega
  have hj : k-i ≤ w.length*r := by
    rw [Nat.add_mul] at hkr
    unfold i
    omega
  exact strict_extend pair_order hw hr (pair_strict hi hi') hj
    (Nat.add_sub_of_le (min_le_left _ _))

lemma strict_top {x y : List ℝ} (hx : NN x) (hp : x.prod < y.prod)
    (hl : x.length = y.length) {r : ℕ} (hr : 1 ≤ r) :
    F (x.length*r) r x < F (x.length*r) r y := by
  have hprod : 0 ≤ x.prod := by
    clear hp hl
    induction x with
    | nil => exact zero_le_one
    | cons a w ih =>
      obtain ⟨ha,hw⟩ := nn_cons.mp hx
      exact mul_nonneg ha (ih hw)
  rw [F_top, hl, F_top]
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hp hprod (Nat.ne_of_gt hr)) (by positivity)

lemma boundary_high {r : ℕ} (hr : 1 ≤ r) (h : FOrder [1] [1/2,1/2]) :
    F (2*r) r [4,1] < F (2*r) r [4,1/2,1/2] := by
  have hzero : F (r+1) r [1] = 0 := by
    simp [F, gen, coeff_P]
  have hi : F (r+1) r [1] < F (r+1) r [1/2,1/2] := by
    rw [hzero]
    apply F_pos (by norm_num)
    simp only [length_cons, length_nil]
    omega
  have hs := strict_extend h (w := [4]) (by norm_num) hr hi
    (j := r-1) (k := 2*r) (by simp) (by omega)
  simpa only [F, gen_append, gen_cons, show gen r [] = 1 by simp [gen], mul_one,
    mul_comm (P r 4), one_mul] using hs

end TouchAux
end KL
end

/- ======== 42   KLExamples ======== -/

/-!
# Explicit pairs with a unique contact threshold

For any prescribed slope α in (2,n), put m = n-2, u = (α-2)/m,
v = (1+m*u)/(m+1). We compare (2,2,u,...,u) to (4,v,...,v).
A separate boundary pair (2,2), (4,1/2,1/2) has contact slope 2.
-/

noncomputable section
namespace KL
open List TouchAux

private lemma contact_one {w : List ℝ} {m : ℕ} {u v : ℝ} (hu : u < 1) (hv : v < 1)
    (hs : 1 + (m:ℝ)*u = ((m:ℝ)+1)*v)
    (hw : Psi w 1 = (m:ℝ)*psi 1 u) :
    Psi (2 :: 2 :: w) 1 = Psi (4 :: replicate (m+1) v) 1 := by
  simp only [psi_cons, psi_repl, Nat.cast_add, Nat.cast_one, hw]
  linarith only [pair_eq one_pos le_rfl, tail_eq le_rfl hu hv hs]

private lemma contact_gap {w : List ℝ} {m : ℕ} {u v t α : ℝ} (hu : u < 1) (hv : v < 1)
    (hs : 1 + (m:ℝ)*u = ((m:ℝ)+1)*v) (ha : α = 1+((m:ℝ)+1)*v)
    (hw : Psi w t = (m:ℝ)*psi t u)
    (ht : 0 < t) (hne : modalSlope (4 :: replicate (m+1) v) t ≠ α) :
    Psi (2 :: 2 :: w) t < Psi (4 :: replicate (m+1) v) t := by
  have ht1 : t ≠ 1 := by
    rintro rfl
    apply hne
    simp only [modalSlope, map_cons, map_replicate, sum_cons, sum_replicate,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, div_one, min_eq_left hv.le,
      min_eq_right (show (1:ℝ) ≤ 4 by norm_num), ha]
  simp only [psi_cons, psi_repl, Nat.cast_add, Nat.cast_one, hw]
  rcases lt_or_gt_of_ne ht1 with h | h
  · linarith only [pair_eq ht h.le, tail_gap ht h hv hs]
  · linarith only [pair_gap h, tail_eq h.le hu hv hs]

private lemma positive_touch {m : ℕ} {u v α : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hs : 1 + (m:ℝ)*u = ((m:ℝ)+1)*v) (ha : α = 1+((m:ℝ)+1)*v) :
    Touch (2 :: 2 :: replicate m u) (4 :: replicate (m+1) v) α := by
  have hu1 := huv.trans hv
  have hv0 := hu.trans huv
  have hw : ∀ b ∈ replicate m u, 0 < b := by
    intro b hb
    exact (mem_replicate.mp hb).2.symm ▸ hu
  have hx : NN (2 :: 2 :: replicate m u) :=
    nn_cons.mpr ⟨by norm_num, nn_cons.mpr ⟨by norm_num, NN.repl hu.le m⟩⟩
  refine ⟨hx,?_,by simp,?_,⟨1,one_pos,contact_one hu1 hv hs (psi_repl _ _ _)⟩,
    fun t ht hne => contact_gap hu1 hv hs ha (psi_repl _ _ _) ht hne,?_⟩
  · intro b hb
    rcases mem_cons.mp hb with he | he
    · rw [he]; norm_num
    · rw [(mem_replicate.mp he).2]; exact hv0
  · simp only [sum_cons, sum_replicate, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    linarith only [hs]
  · intro k r hk hr hkr
    rcases hkr.eq_or_lt with he | he
    · rw [he]
      apply strict_top hx _ (by simp) hr
      simp only [prod_cons, prod_replicate]
      linarith only [product_gap hu huv hv hs]
    · have hz := (FOrder_of_L (nn_cons.mpr ⟨zero_le_one,NN.repl hu.le _⟩)
        (NN.repl hv0.le _) (tail_order hu1 hv hs)).cons (a := 4) (by norm_num)
      exact (strict_below hw hk hr he).trans_le (hz r hr k)

theorem interior_touch {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (ha : 2 < α) (hb : α < n) :
    ∃ x y : List ℝ, x.length = n ∧ y.length = n ∧ Touch x y α := by
  let m := n-2
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (by unfold m; omega)
  have he : (m:ℝ)+2 = n := by exact_mod_cast (show m+2=n by unfold m; omega)
  let u := (α-2)/(m:ℝ)
  let v := (α-1)/((m:ℝ)+1)
  have hu : 0 < u := div_pos (sub_pos.mpr ha) hm
  have hv : v < 1 := (div_lt_one (by positivity)).mpr (by linarith only [hb,he])
  have hmu : (m:ℝ)*u = α-2 := mul_div_cancel₀ _ hm.ne'
  have hmv : ((m:ℝ)+1)*v = α-1 := mul_div_cancel₀ _ (by positivity)
  have huv : u < v := by
    apply (mul_lt_mul_iff_right₀ hm).mp
    linarith only [hv,hmu,hmv]
  have h := positive_touch (α := α) (m := m) hu huv hv
    (by linarith only [hmu,hmv]) (by linarith only [hmv])
  refine ⟨_,_,?_,?_,h⟩ <;> simp [m] <;> omega

theorem boundary_touch :
    ∃ x y : List ℝ, x.length = 2 ∧ y.length = 3 ∧ Touch x y 2 := by
  have hs : 1 + ((1:ℕ):ℝ)*0 = (((1:ℕ):ℝ)+1)*(1/2) := by norm_num
  have hu : (0:ℝ) < 1 := one_pos
  have hv : (1:ℝ)/2 < 1 := by norm_num
  have hw (t : ℝ) (ht : 0 < t) : Psi [] t = ((1:ℕ):ℝ)*psi t 0 := by
    simp [Psi, psi, ht.le]
  refine ⟨[2,2],[4,1/2,1/2],rfl,rfl,by norm_num,by norm_num,by simp,by norm_num,
    ⟨1,one_pos, contact_one hu hv hs (hw 1 one_pos)⟩,?_,?_⟩
  · intro t ht hne
    exact contact_gap hu hv hs (α := 2) (by norm_num) (hw t ht) ht hne
  · intro k r hk hr hkr
    have hl : L [1] [1/2,1/2] := by
      intro t ht
      have h := tail_order hu hv hs t ht
      simpa [Psi,psi,ht.le] using h
    have ho := FOrder_of_L (by norm_num) (by norm_num) hl
    change k ≤ 2*r at hkr
    rcases hkr.eq_or_lt with he | he
    · rw [he]
      exact (pair_order r hr _).trans_lt (boundary_high hr ho)
    · exact (pair_strict hk he).trans_le ((ho.cons (a := 4) (by norm_num)) r hr k)

end KL

#print axioms KL.interior_touch
#print axioms KL.boundary_touch
end

/- ======== 43   KLSharp ======== -/

/-!
# Sharp sampling theorem

For every n ≥ 3 the three conditions below are necessary and sufficient
for a subset of the coefficients to detect the Klemeš order on all
nonnegative n-vectors. In particular, testing infinitely often just
above slope two cannot replace the left-hand condition at two.
-/

noncomputable section
namespace KL
open List Set

variable {D : ℕ → ℕ → Prop} {n : ℕ}

theorem Determines.boundary (h : Determines n D) (hn : 3 ≤ n) : TwoLimit D := by
  intro a ha ha2 N
  by_contra hmiss
  obtain ⟨x,y,hx,hy,htouch⟩ := boundary_touch
  refine h.no_miss htouch (by omega) (by omega) (E := Iic a) isClosed_Iic
    (not_le.mpr ha2) N ?_
  intro k r hrN hr _ hkr hD
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  apply (div_le_iff₀ hr0).mpr
  apply le_of_not_gt
  intro hlt
  rw [hx] at hkr
  exact hmiss ⟨k,r,hrN,hlt,by exact_mod_cast hkr,hD⟩

theorem Determines.interior (h : Determines n D) (hn : 3 ≤ n) : InteriorTests n D := by
  intro a b ha hab hb N
  by_contra hmiss
  obtain ⟨α,haα,hαb⟩ := exists_between hab
  obtain ⟨x,y,hx,hy,htouch⟩ := interior_touch hn (ha.trans haα) (hαb.trans_le hb)
  refine h.no_miss htouch (by omega) hy.le (E := (Ioo a b)ᶜ)
    isOpen_Ioo.isClosed_compl (not_not.mpr ⟨haα,hαb⟩) N ?_
  intro k r hrN hr _ _ hD hinside
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  exact hmiss ⟨k,r,hrN,(lt_div_iff₀ hr0).mp hinside.1,(div_lt_iff₀ hr0).mp hinside.2,hD⟩

theorem sharp_sampling (hn : 3 ≤ n) (D : ℕ → ℕ → Prop) :
    Determines n D ↔ MassTest D ∧ TwoLimit D ∧ InteriorTests n D :=
  ⟨fun h => ⟨h.mass (by omega),h.boundary hn,h.interior hn⟩,
    fun ⟨hm,hb,hi⟩ => determines_of_tests hm hb hi⟩

/-- Exact-dimension formulation, with all sample requirements expanded. -/
theorem exact_sampling_criterion (hn : 3 ≤ n) (D : ℕ → ℕ → Prop) :
    (∀ x y : List ℝ, x.length = n → y.length = n → NN x → NN y →
      (L x y ↔ ∀ k r : ℕ, 1 ≤ k → 1 ≤ r → D k r → F k r x ≤ F k r y)) ↔
    (∃ k r : ℕ, 1 ≤ k ∧ k ≤ r ∧ D k r) ∧
    (∀ a : ℝ, 0 < a → a < 2 → ∀ N : ℕ, ∃ k r : ℕ, N ≤ r ∧
      a * r < (k:ℝ) ∧ (k:ℝ) ≤ 2*r ∧ D k r) ∧
    (∀ a b : ℝ, 2 < a → a < b → b ≤ (n:ℝ) → ∀ N : ℕ, ∃ k r : ℕ,
      N ≤ r ∧ a * r < (k:ℝ) ∧ (k:ℝ) < b * r ∧ D k r) :=
  determines_iff_dim.symm.trans (sharp_sampling hn D)

end KL

#check KL.exact_sampling_criterion
#print axioms KL.sharp_sampling
#print axioms KL.exact_sampling_criterion
end

/- ======== 44   KLSmall ======== -/

/-!
# Determining sets on the nonnegative cone in dimensions zero, one and two

In dimension two a single top coefficient suffices to compare the
products. If no top coefficient is available, an unbounded sequence of
cutoffs approaching slope two is necessary. The counterexample starts
at (2,2) versus (4,1), where the only tied positive degree is the top.
-/

noncomputable section
namespace KL
open List Real Filter Set Topology

variable {x y : List ℝ} {a b c d : ℝ} {r n : ℕ} {D : ℕ → ℕ → Prop}

private lemma prod_nonneg_list (hx : NN x) : 0 ≤ x.prod := by
  induction x with
  | nil => exact zero_le_one
  | cons u x ih =>
    obtain ⟨hu,hx⟩ := nn_cons.mp hx
    exact mul_nonneg hu (ih hx)

/-- A sample at slope n compares the products of n entries. -/
lemma top_comparison (hx : NN x) (hy : NN y) (hxn : x.length = n) (hyn : y.length = n)
    (hr : 1 ≤ r) : F (n*r) r x ≤ F (n*r) r y ↔ x.prod ≤ y.prod := by
  have h₁ := F_top x r
  have h₂ := F_top y r
  rw [hxn] at h₁
  rw [hyn] at h₂
  rw [h₁,h₂,div_le_div_iff_of_pos_right (by positivity)]
  exact pow_le_pow_iff_left₀ (prod_nonneg_list hx) (prod_nonneg_list hy) (Nat.ne_of_gt hr)

private lemma log_le_kernel {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    t * (1 + log u - log t) ≤ psi t u := by
  rcases le_or_gt t u with h|h
  · exact (psi_log ht h).ge
  rw [psi, if_pos h.le]
  have hl := log_le_sub_one_of_pos (div_pos hu ht)
  rw [log_div hu.ne' ht.ne'] at hl
  have he := mul_le_mul_of_nonneg_left hl ht.le
  rw [mul_sub t (u/t), mul_div_cancel₀ _ ht.ne'] at he
  linarith only [he]

private lemma two_of_sum_prod (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b ≤ c+d) (hp : a*b ≤ c*d) : L [a,b] [c,d] := by
  have hx : NN [a,b] := by simp [ha,hb]
  have hy : NN [c,d] := by simp [hc,hd]
  apply barrier hx hy (a := min a b) (M := c+d) (le_min ha hb)
  · exact fun u hu => by simpa using List.single_le_sum hy u hu
  · simpa using hs
  · intro t ht hmin
    obtain ⟨hta,htb⟩ := le_min_iff.mp hmin
    have ha' := ht.trans_le hta
    have hb' := ht.trans_le htb
    have hcd := (mul_pos ha' hb').trans_le hp
    have hc' := pos_of_mul_pos_left hcd hd
    have hd' := pos_of_mul_pos_right hcd hc
    have hlog := Real.log_le_log (mul_pos ha' hb') hp
    rw [Real.log_mul ha'.ne' hb'.ne',Real.log_mul hc'.ne' hd'.ne'] at hlog
    simp only [Psi,map_cons,map_nil,sum_cons,sum_nil,add_zero,psi_log ht hta,psi_log ht htb]
    linarith only [mul_le_mul_of_nonneg_left hlog ht.le,
      log_le_kernel hc' ht, log_le_kernel hd' ht]
  · rcases le_total a b with h|h
    · rw [min_eq_left h]
      simp only [List.filter_cons,decide_eq_true_eq]
      split_ifs <;> simp_all
    · rw [min_eq_right h]
      apply at_most_one
      intro u hu _
      exact (List.mem_singleton.mp hu).le

private lemma shape_two (h : x.length = 2) : ∃ u v, x = [u,v] := by
  match x with
  | [] => simp at h
  | [_] => simp at h
  | u :: v :: z =>
    have hz : z = [] := by simpa using h
    exact ⟨u,v,by rw [hz]⟩

/-- The familiar sum/product test in dimension two, including zeros. -/
theorem L_pair_iff (hx : NN x) (hy : NN y) (hxl : x.length = 2) (hyl : y.length = 2) :
    L x y ↔ x.sum ≤ y.sum ∧ x.prod ≤ y.prod := by
  constructor
  · intro h
    exact ⟨h.sum_le hx hy, (top_comparison hx hy hxl hyl (le_refl 1)).mp
      (FOrder_of_L hx hy h 1 le_rfl _)⟩
  · rintro ⟨hs,hp⟩
    obtain ⟨a,b,rfl⟩ := shape_two hxl
    obtain ⟨c,d,rfl⟩ := shape_two hyl
    simp only [nn_cons,nn_nil,and_true] at hx hy
    exact two_of_sum_prod hx.1 hx.2 hy.1 hy.2 (by simpa using hs) (by simpa using hp)

theorem sharp_sampling_zero (D : ℕ → ℕ → Prop) : Determines 0 D := by
  intro x y hx hy _ _ _
  simp only [Nat.le_zero, List.length_eq_zero_iff] at hx hy
  rw [hx,hy]
  exact fun _ _ => le_rfl

theorem sharp_sampling_one (D : ℕ → ℕ → Prop) : Determines 1 D ↔ MassTest D := by
  constructor
  · exact fun h => h.mass le_rfl
  · intro h
    obtain ⟨k,r,hk,hkr,hd⟩ := h
    intro x y hxl _ hx hy htest
    have hs := (mass_comparison hx hy hk hkr).mp (htest _ _ hk (hk.trans hkr) hd)
    exact barrier hx hy le_rfl (M := y.sum) (List.single_le_sum hy) hs
      (fun _ ht ht' => (ht.not_ge ht').elim) ((List.length_filter_le _ _).trans hxl)

private lemma determines_two_top (hm : MassTest D)
    (ht : ∃ r : ℕ, 1 ≤ r ∧ D (2*r) r) : Determines 2 D := by
  obtain ⟨k,s,hk,hks,hd⟩ := hm
  obtain ⟨r,hr,hrd⟩ := ht
  apply determines_iff_dim.mpr
  intro x y hxl hyl hx hy
  constructor
  · exact fun h i j _ hj _ => FOrder_of_L hx hy h j hj i
  · intro h
    exact (L_pair_iff hx hy hxl hyl).mpr
      ⟨(mass_comparison hx hy hk hks).mp (h _ _ hk (hk.trans hks) hd),
       (top_comparison hx hy hxl hyl hr).mp (h _ _ (by omega) hr hrd)⟩

private lemma two_gap (ha : a < 2) (t : ℝ) (ht : 0 < t)
    (h : modalSlope [4,1] t ∈ Iic a) : Psi [2,2] t < Psi [4,1] t := by
  have ht1 : 1 < t := by
    by_contra! ht1
    have he := slope_small (y := [4,1]) ht (by
      intro u hu
      rw [List.mem_cons, List.mem_singleton] at hu
      rcases hu with rfl | rfl <;> linarith)
    rw [he] at h
    exact ha.not_ge (by simpa using h)
  simpa [Psi] using TouchAux.pair_gap ht1

private lemma two_perturb (R : ℕ) (hC : 1 < c) :
    ∃ d : ℝ, 1 < d ∧ d ≤ c ∧ d ≤ 5/4 ∧
      ∀ k r : ℕ, 1 ≤ k → r < R → k < 2*r →
        F k r (scale d [2,2]) ≤ F k r [4,1] := by
  have hle : ∀ᶠ d : ℝ in 𝓝 1, ∀ r ∈ Finset.range R, ∀ k ∈ Finset.range (2*r),
      1 ≤ k → F k r (scale d [2,2]) ≤ F k r [4,1] := by
    refine (eventually_all_finset _).mpr (fun r _ =>
      (eventually_all_finset _).mpr (fun k hk => ?_))
    by_cases hk1 : 1 ≤ k
    · have hc : Continuous (fun d : ℝ => d^k * F k r [2,2]) :=
        (continuous_id'.pow k).mul continuous_const
      have hh : (1:ℝ)^k * F k r [2,2] < F k r [4,1] := by
        simpa using TouchAux.pair_strict hk1 (Finset.mem_range.mp hk)
      filter_upwards [hc.continuousAt.tendsto.eventually_lt_const hh] with d hd
      intro _
      rw [scale_F]
      exact hd.le
    · exact Eventually.of_forall (fun _ hi => False.elim (hk1 hi))
  have hh := ((hle.and (gt_mem_nhds hC)).and
    (gt_mem_nhds (show (1:ℝ) < 5/4 by norm_num))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 1))
  obtain ⟨d,⟨⟨hsmall,hdc⟩,hd5⟩,hd⟩ := (hh.and self_mem_nhdsWithin).exists
  exact ⟨d,hd,le_of_lt hdc,le_of_lt hd5,fun k r hk hr hkr =>
    hsmall r (Finset.mem_range.mpr hr) k (Finset.mem_range.mpr hkr) hk⟩

private lemma two_necessity (h : Determines 2 D)
    (htop : ¬∃ r : ℕ, 1 ≤ r ∧ D (2*r) r) : TwoLimit D := by
  intro a ha0 ha N
  by_contra hmiss
  have hx : NN [2,2] := by norm_num
  have hy : NN [4,1] := by norm_num
  obtain ⟨ε,he,R,hR⟩ := off_contact_of_gap hx (y := [4,1])
    (by norm_num) (by simp) (by simp) isClosed_Iic (two_gap ha)
  obtain ⟨d,hd,hdε,hd5,hfin⟩ := two_perturb (max N R) (one_lt_exp_iff.mpr he)
  have hd0 := zero_lt_one.trans hd
  have hn := scale_nn hx hd0.le
  have hs : (scale d [2,2]).sum ≤ [4,1].sum := by
    simp only [scale,map_cons,map_nil,sum_cons,sum_nil]
    linarith only [hd5]
  have hsamp : Samples D (scale d [2,2]) [4,1] := by
    intro k r hk hr htest
    rcases le_or_gt k r with hk'|hk'
    · exact (mass_comparison hn hy hk hk').mpr hs
    rcases lt_trichotomy k (2*r) with hkr|hkr|hkr
    · rcases lt_or_ge r (max N R) with hsmall|hbig
      · exact hfin k r hk hsmall hkr
      obtain ⟨hrN,hrR⟩ := max_le_iff.mp hbig
      have ha' : (k:ℝ)/r ∈ Iic a := by
        apply (div_le_iff₀ (Nat.cast_pos.mpr hr : (0:ℝ) < r)).mpr
        apply le_of_not_gt
        exact fun hg => hmiss ⟨k,r,hrN,hg,by exact_mod_cast hkr.le,htest⟩
      have hcmp := hR k r hrR hr hk'.le hkr.le ha'
      rw [scale_F]
      rw [mul_comm ε,Real.exp_nat_mul] at hcmp
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0.le hdε k)
        (gen_pos r hx k)).trans hcmp
    · exact False.elim (htop ⟨r,hr,hkr ▸ htest⟩)
    · rw [degree_bound _ (show (scale d [2,2]).length*r < k by simpa [scale] using hkr)]
      exact gen_pos r hy k
  have hL := h _ _ (by simp [scale]) (by simp) hn hy hsamp
  have hprod := ((L_pair_iff hn hy (by simp [scale]) (by simp)).mp hL).2
  simp only [scale,map_cons,map_nil,prod_cons,prod_nil] at hprod
  nlinarith only [hprod,hd,sq_nonneg (d-1)]

theorem sharp_sampling_two (D : ℕ → ℕ → Prop) :
    Determines 2 D ↔ MassTest D ∧ (TwoLimit D ∨ ∃ r : ℕ, 1 ≤ r ∧ D (2*r) r) := by
  constructor
  · intro h
    refine ⟨h.mass (by decide), or_iff_not_imp_right.mpr (two_necessity h)⟩
  · rintro ⟨hm,h₂|ht⟩
    · apply determines_of_tests hm h₂
      intro a b ha hab hb
      norm_num at hb
      exact False.elim (ha.not_ge (hab.le.trans hb))
    · exact determines_two_top hm ht

end KL

#print axioms KL.L_pair_iff
#print axioms KL.sharp_sampling_zero
#print axioms KL.sharp_sampling_one
#print axioms KL.sharp_sampling_two
end

/- ======== 45   KLFinite ======== -/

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

/- ======== 46   KLProbTriple ======== -/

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

/- ======== 47   KLProbTouch ======== -/

/-! # Contact pairs of equal mass, away from the low slopes -/

noncomputable section
namespace KL

structure EqualTouch (x y : List ℝ) (a : ℝ) : Prop where
  shape : ∃ w : List ℝ, x = 10 :: 2 :: w
  nn : NN x
  positive : ∀ u ∈ y, 0 < u
  cap : ∀ u ∈ y, u ≤ 8
  equal : x.sum = y.sum
  contact : Psi x 1 = Psi y 1
  gap : ∀ t : ℝ, 0 < t → t ≤ 9 → modalSlope y t ≠ a → Psi x t < Psi y t
  strict : ∀ k r : ℕ, 1 ≤ r → r < k → k ≤ x.length*r → F k r x < F k r y

end KL
end

/- ======== 48   KLProbTests ======== -/

/-!
# Tests on a fixed total-mass slice

A comparison on the first band detects the maximum. The one-exception
bound then moves the critical slope from two to three.
-/

noncomputable section
namespace KL
open List Real Set Filter Topology

def LowSamples (D : ℕ → ℕ → Prop) : Prop :=
  ∀ N : ℕ, ∃ k r : ℕ, N ≤ r ∧ r < k ∧ k ≤ 2*r ∧ D k r

def DeterminesEqual (n : ℕ) (D : ℕ → ℕ → Prop) : Prop :=
  ∀ x y : List ℝ, x.length ≤ n → y.length ≤ n → NN x → NN y →
    x.sum = y.sum → Samples D x y → L x y

variable {x y w : List ℝ} {n : ℕ} {D : ℕ → ℕ → Prop} {a b c α : ℝ}

lemma three_large (hx : NN x) (hy : NN y) (hs : x.sum = y.sum)
    (hm : ∀ d ∈ y, 0 < d → ∃ u ∈ x, d ≤ u) (hbad : ¬ L x y) :
    ∃ t : ℝ, 0 < t ∧ Psi y t < Psi x t ∧ 3 ≤ modalSlope x t ∧
      (∀ r : ℕ, 3*r ≤ modalDegree r x t) := by
  have hn : x ≠ [] := by
    rintro rfl
    exact hbad (fun t ht => by simpa [show Psi [] t = 0 by simp [Psi]] using Psi_nonneg hy ht)
  obtain ⟨c,v,hp,hc⟩ := largest hn
  have hyc : ∀ d ∈ y, d ≤ c := by
    intro d hd
    rcases (hy d hd).eq_or_lt with he|hpos
    · exact he.symm.le.trans (hx c (hp.mem_iff.mpr mem_cons_self))
    obtain ⟨u,hu,hdu⟩ := hm d hd hpos
    rcases mem_cons.mp (hp.mem_iff.mp hu) with rfl|hu
    · exact hdu
    exact hdu.trans (hc u hu)
  have hv : v ≠ [] := by
    rintro rfl
    have hL := barrier (hx.perm hp) hy (le_refl (0:ℝ)) hyc
      (hp.sum_eq.ge.trans hs.le) (fun _ ht h => False.elim (ht.not_ge h))
      (at_most_one c (by simp))
    exact hbad (hL.perm hp.symm (.refl _))
  obtain ⟨b,w,hb,hbw⟩ := largest hv
  have hbc := hc b (hb.mem_iff.mpr mem_cons_self)
  have hp' : x ~ b :: c :: w := (hp.trans (hb.cons c)).trans (Perm.swap b c w)
  obtain ⟨a,ha,_,hmax⟩ :=
    peak (x := 0 :: w) (fun _ => True) ⟨0,mem_cons_self,trivial⟩
  have ha0 := hmax 0 mem_cons_self trivial
  have hlow : ¬ ∀ t : ℝ, 0 < t → t ≤ a → Psi (b :: c :: w) t ≤ Psi y t := by
    intro h
    have hL := barrier (hx.perm hp') hy ha0 hyc (hp'.sum_eq.ge.trans hs.le) h
      (at_most_one b (cut_large le_rfl (fun u hu _ =>
        hmax u (mem_cons_of_mem _ hu) trivial)))
    exact hbad (hL.perm hp'.symm (.refl _))
  push_neg at hlow
  obtain ⟨t,ht,hta,hgap⟩ := hlow
  have haw : a ∈ w := (mem_cons.mp ha).resolve_left (ht.trans_le hta).ne'
  have htb := hta.trans (hbw a haw)
  have htc := htb.trans hbc
  have hq := hp'.trans (((perm_cons_erase haw).cons c).cons b)
  refine ⟨t,ht,by rwa [psi_perm hp'],?_,?_⟩
  · have hsum := (hq.map (fun u => min (u/t) 1)).sum_eq
    unfold modalSlope
    rw [hsum,map_cons,map_cons,map_cons,sum_cons,sum_cons,sum_cons,
      min_eq_right ((one_le_div ht).mpr htb),min_eq_right ((one_le_div ht).mpr htc),
      min_eq_right ((one_le_div ht).mpr hta)]
    have hw := (nn_cons.mp (nn_cons.mp (nn_cons.mp (hx.perm hq)).2).2).2
    have h0 : 0 ≤ ((w.erase a).map (fun u => min (u/t) 1)).sum := by
      apply List.sum_nonneg
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
      exact le_min (div_nonneg (hw u hu) ht.le) zero_le_one
    linarith only [h0]
  · intro r
    have hsum := (hq.map (fun u => mode r (u/t))).sum_eq
    unfold modalDegree
    rw [hsum,map_cons,map_cons,map_cons,sum_cons,sum_cons,sum_cons]
    simp [mode,min_eq_right ((one_le_div ht).mpr htc),min_eq_right ((one_le_div ht).mpr hta),
      min_eq_right ((one_le_div ht).mpr htb)]
    omega

theorem determines_equal_of_max (h₃ : LimitAt 3 D) (hd : AboveTests 3 n D)
    (hxn : x.length ≤ n) (hx : NN x) (hy : NN y) (hs : x.sum = y.sum)
    (hm : ∀ d ∈ y, 0 < d → ∃ u ∈ x, d ≤ u) (htest : Samples D x y) : L x y := by
  by_contra hn
  obtain ⟨t,ht,hgap,hslope,hdeg⟩ := three_large hx hy hs hm hn
  apply detect_threshold h₃ hd hxn hx hy htest ht hgap hslope
  intro r
  exact_mod_cast hdeg r

lemma EqualTouch.nnY (h : EqualTouch x y α) : NN y := fun u hu => (h.positive u hu).le

lemma EqualTouch.mass (h : EqualTouch x y α) : 12 ≤ y.sum := by
  rw [← h.equal]
  obtain ⟨w,rfl⟩ := h.shape
  have h0 := List.sum_nonneg (nn_cons.mp (nn_cons.mp h.nn).2).2
  simp only [sum_cons]
  linarith

theorem off_contact_equal (hx : NN x) (hy : ∀ u ∈ y, 0 < u)
    (hx0 : 0 < x.length) (hxy : x.length ≤ y.length)
    (hcap : ∀ u ∈ y, u ≤ 8) (hmass : 0 < y.sum)
    {E : Set ℝ} (hE : IsClosed E)
    (hg : ∀ t : ℝ, 0 < t → t ≤ 9 → modalSlope y t ∈ E → Psi x t < Psi y t) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ R : ℕ, ∀ k r : ℕ, R ≤ r → 1 ≤ r → r ≤ k →
      k ≤ x.length*r → (k:ℝ)/r ∈ E → y.sum/9 ≤ (k:ℝ)/r →
        exp (ε*k) * F k r x ≤ F k r y := by
  have hgap : ∀ t : ℝ, 0 < t → modalSlope y t ∈ E ∩ Ici (y.sum/9) → Psi x t < Psi y t := by
    intro t ht hm
    apply hg t ht _ hm.1
    by_contra! ht9
    have hh : y.sum/9 ≤ modalSlope y t := hm.2
    rw [slope_big ht (fun u hu => (hcap u hu).trans (by linarith))] at hh
    exact (div_lt_div_of_pos_left hmass
      (by norm_num) ht9).not_ge hh
  obtain ⟨ε,he,R,hR⟩ := off_contact_of_gap hx hy hx0 hxy
    (hE.inter isClosed_Ici) hgap
  exact ⟨ε,he,R,fun k r hr hr' hkr htop hev hmin => hR k r hr hr' hkr htop ⟨hev,hmin⟩⟩

end KL

#print axioms KL.determines_equal_of_max
#print axioms KL.off_contact_equal
end

/- ======== 49   KLProbMargin ======== -/

/-! # Stability of the strict finite tests and a two-coordinate obstruction -/

noncomputable section
namespace KL
open List Real Filter Topology Set Polynomial
variable {x y : List ℝ}

/-- One multiplicative margin for all tests in a finite set. -/
lemma finite_margin {D : ℕ → ℕ → Prop}
    (hs : ∀ k r : ℕ, 1 ≤ r → r < k → k ≤ x.length*r → D k r → F k r x < F k r y)
    (R : ℕ) {C : ℝ} (hC : 1 < C) :
    ∃ c : ℝ, 1 < c ∧ c < C ∧ c < 3/2 ∧
      ∀ k r : ℕ, 1 ≤ r → r < k → r < R → k ≤ x.length*r → D k r →
        c^k * F k r x ≤ F k r y := by
  have hle : ∀ᶠ c : ℝ in 𝓝 1, ∀ r ∈ Finset.range R, ∀ k ∈ Finset.range (x.length*r+1),
      1 ≤ r → r < k → D k r → c^k * F k r x ≤ F k r y := by
    refine (eventually_all_finset _).mpr (fun r _ =>
      (eventually_all_finset _).mpr (fun k hk => ?_))
    by_cases hv : 1 ≤ r ∧ r < k ∧ D k r
    · have hc : Continuous (fun c : ℝ => c^k * F k r x) := (continuous_id'.pow k).mul continuous_const
      have hh : (1:ℝ)^k * F k r x < F k r y := by
        simpa using hs k r hv.1 hv.2.1 (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hv.2.2
      filter_upwards [hc.continuousAt.tendsto.eventually_lt_const hh] with c hlt
      exact fun _ _ _ => hlt.le
    · exact Eventually.of_forall (fun _ hr hk hd => False.elim (hv ⟨hr,hk,hd⟩))
  have hh := (hle.and (gt_mem_nhds (lt_min hC (show (1:ℝ) < 3/2 by norm_num)))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 1))
  obtain ⟨c,⟨hsmall,hc⟩,hc1⟩ := (hh.and self_mem_nhdsWithin).exists
  obtain ⟨hcC,hc3⟩ := lt_min_iff.mp hc
  exact ⟨c,hc1,hcC,hc3,fun k r hr hk hrR hkr =>
    hsmall r (Finset.mem_range.mpr hrR) k (Finset.mem_range.mpr (Nat.lt_succ_of_le hkr)) hr hk⟩

lemma low_pair_strict (k r : ℕ) (_hr : 1 ≤ r) (hrk : r < k) (hkr : k ≤ [2,1].length*r) :
    F k r [2,1] < F k r [2,1/2,1/2] := by
  have hx : NN [1] := by simp
  have hy : NN [1/2,1/2] := by norm_num
  have ht (i : ℕ) : F i r [1] ≤ F i r [1/2,1/2] := by
    rcases le_or_gt i r with hi|hi
    · by_cases hi0 : i = 0
      · simp only [hi0,F_zero,le_refl]
      exact (mass_comparison hx hy (by omega) hi).mpr (by norm_num)
    rw [degree_bound _ (by simpa using hi)]
    exact gen_pos r hy i
  have hlt : F k r [1] < F k r [1/2,1/2] := by
    rw [degree_bound _ (by simpa using hrk)]
    exact F_pos (by norm_num) (by simpa using hkr)
  change (P r 2 * gen r [1]).coeff k < (P r 2 * gen r [1/2,1/2]).coeff k
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_lt_sum
  · exact fun ij _ => mul_le_mul_of_nonneg_left (ht _) (P_pos _ (by norm_num) _)
  refine ⟨(0,k),Finset.mem_antidiagonal.mpr (by simp),?_⟩
  exact mul_lt_mul_of_pos_left hlt (show 0 < (P r 2).coeff 0 by simp [coeff_P])

end KL
#print axioms KL.finite_margin
#print axioms KL.low_pair_strict
end

/- ======== 50   KLProbShift ======== -/

/-! # A mass-preserving perturbation at the contact threshold -/

noncomputable section
namespace KL

def shift (c a b : ℝ) (w : List ℝ) := (a-(c-1))::(b+(c-1))::w

lemma shift_nn {a b c : ℝ} {w : List ℝ} (hw : NN w) (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hc : 1 < c) (hc' : c < 3/2) : NN (shift c a b w) := by
  exact nn_cons.mpr ⟨by linarith,nn_cons.mpr ⟨by linarith,hw⟩⟩

private lemma psi_scale_le {w : List ℝ} (hw : NN w) {c t : ℝ} (hc : 1 ≤ c)
    (ht : 0 < t) : Psi w t ≤ Psi (scale c w) t := by
  induction w with
  | nil => exact le_rfl
  | cons u w ih =>
    obtain ⟨hu,hw⟩ := nn_cons.mp hw
    exact add_le_add ((strictMono_psi ht).monotone (le_mul_of_one_le_left hu hc)) (ih hw)

/-- Each coordinate after the perturbation is bounded by the corresponding
coordinate of the dilation by c. -/
lemma shift_bound {a b c : ℝ} {w : List ℝ} (hw : NN w) (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hc : 1 < c) (hc' : c < 3/2) (k r : ℕ) (hr : 1 ≤ r) :
    F k r (shift c a b w) ≤ c^k * F k r (a :: b :: w) := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hna : a-(c-1) ≤ c*a := by linarith only [hc,le_mul_of_one_le_left ha0 hc.le]
  have hnb : b+(c-1) ≤ c*b := by
    linarith only [mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hb)]
  have hx : NN (a :: b :: w) := nn_cons.mpr ⟨ha0,nn_cons.mpr ⟨hb0,hw⟩⟩
  have h : L (shift c a b w) (scale c (a :: b :: w)) := by
    intro t ht
    have hm := (strictMono_psi ht).monotone
    exact add_le_add (hm hna) (add_le_add (hm hnb) (psi_scale_le hw hc.le ht))
  rw [← scale_F]
  exact FOrder_of_L (shift_nn hw ha hb hc hc') (scale_nn hx (zero_lt_one.trans hc).le) h r hr k

lemma shift_fails_at_contact {w y : List ℝ} {c : ℝ} (h : Psi (10 :: 2 :: w) 1 = Psi y 1)
    (hc : 1 < c) (hc' : c < 3/2) : ¬ L (shift c 10 2 w) y := by
  have ha : 1 ≤ 10-(c-1) := by linarith
  have hb : 1 ≤ 2+(c-1) := by linarith
  have hp : 10*2 < (10-(c-1))*(2+(c-1)) := by
    linarith only [mul_pos (sub_pos.mpr hc) (show 0 < 9-c by linarith)]
  have hl := Real.log_lt_log (by norm_num) hp
  rw [Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (zero_lt_one.trans_le ha).ne' (zero_lt_one.trans_le hb).ne'] at hl
  intro hL
  have he := (hL 1 one_pos).trans h.ge
  simp only [shift,psi_cons,psi_log one_pos ha,psi_log one_pos hb,
    psi_log one_pos (by norm_num : (1:ℝ) ≤ 10),psi_log one_pos (by norm_num : (1:ℝ) ≤ 2)] at he
  linarith only [hl,he]

end KL

#print axioms KL.shift_bound
#print axioms KL.shift_fails_at_contact
end

/- ======== 51   KLBinomialBasic ======== -/

/-!
# One-box probabilities and the union bound

Throughout these files the polynomial coefficients are left in their
natural exponential normalization. At total mass S, multiply by k!/S^k
to get the corresponding probabilities.
-/

noncomputable section
namespace KL.Binomial
open Polynomial List Set

variable {x y z : List ℝ} {S p q a : ℝ} {k r : ℕ}

def cdf (k r : ℕ) (S a : ℝ) : ℝ :=
  (P r a * P k (S-a)).coeff k

def overflow (k r : ℕ) (S a : ℝ) : ℝ :=
  ((P k a - P r a) * P k (S-a)).coeff k

private lemma full_coeff (z : List ℝ) {j : ℕ} (h : j ≤ k) :
    (gen k z).coeff j = (P k z.sum).coeff j := by
  rw [coeff_P, if_pos h]
  apply (eq_div_iff (show (j.factorial:ℝ) ≠ 0 by positivity)).mpr
  rw [mul_comm]
  exact mass_coeff z h

private lemma full_rest (w : ℝ[X]) (z : List ℝ) (k : ℕ) :
    (w * gen k z).coeff k = (w * P k z.sum).coeff k := by
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have he := Finset.mem_antidiagonal.mp hij
  rw [full_coeff z (show ij.2 ≤ k by omega)]

lemma overflow_eq (k r : ℕ) (S a : ℝ) :
    overflow k r S a = (P k S).coeff k - cdf k r S a := by
  have h := full_coeff [a,S-a] (le_refl k)
  simp only [gen_cons, show gen k [] = 1 by simp [gen], mul_one,
    sum_cons, sum_nil, add_zero, add_sub_cancel] at h
  rw [overflow, sub_mul, coeff_sub, h, cdf]

private lemma pos_diff (ha : 0 ≤ a) (hrk : r ≤ k) : Pos (P k a - P r a) := by
  intro j
  rw [coeff_sub, sub_nonneg]
  by_cases h : j ≤ r
  · simp [coeff_P, h, h.trans hrk]
  · rw [coeff_P, if_neg h]
    exact P_pos k ha _

lemma overflow_nonneg (ha : 0 ≤ a) (haS : a ≤ S) (hrk : r ≤ k) :
    0 ≤ overflow k r S a :=
  ((pos_diff ha hrk).mul (P_pos k (sub_nonneg.mpr haS))) k

private lemma cdf_deriv (S a : ℝ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    HasDerivAt (cdf k r S)
      ((dP r a * P k (S-a) - P r a * dP k (S-a)).coeff k) a := by
  have h := (coeffDeriv_P hr (hasDerivAt_id' a)).mul
    (coeffDeriv_P hk ((hasDerivAt_id' a).const_sub S))
  simpa only [cdf, map_one, one_mul, map_neg, neg_mul, mul_neg, sub_eq_add_neg] using h k

private lemma cdf_deriv_nonpos (ha : 0 ≤ a) (haS : a ≤ S)
    (hk : 1 ≤ k) :
    (dP r a * P k (S-a) - P r a * dP k (S-a)).coeff k ≤ 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [dP,dP, mul_assoc, mul_left_comm (P r a) X, ← mul_sub, coeff_X_mul, coeff_sub,
    sub_nonpos, coeff_mul, coeff_mul]
  refine Finset.sum_le_sum fun ab hab => ?_
  have hsum := Finset.mem_antidiagonal.mp hab
  have he : (P (j+1) (S-a)).coeff ab.2 = (P (j+1-1) (S-a)).coeff ab.2 := by
    simp [coeff_P, show ab.2 ≤ j by omega, show ab.2 ≤ j+1 by omega]
  rw [he]
  have h := pos_diff ha (Nat.sub_le r 1) ab.1
  rw [coeff_sub, sub_nonneg] at h
  exact mul_le_mul_of_nonneg_right h (P_pos _ (sub_nonneg.mpr haS) _)

lemma cdf_mono (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ S) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    cdf k r S q ≤ cdf k r S p := by
  have h : AntitoneOn (cdf k r S) (Icc (0 : ℝ) S) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun a _ => (cdf_deriv S a hr hk).continuousAt.continuousWithinAt
    · exact fun a _ => (cdf_deriv S a hr hk).differentiableAt.differentiableWithinAt
    · intro a ha
      obtain ⟨ha,haS⟩ := interior_subset ha
      rw [(cdf_deriv S a hr hk).deriv]
      exact cdf_deriv_nonpos ha haS hk
  exact h ⟨hp,hpq.trans hq⟩ ⟨hp.trans hpq,hq⟩ hpq

lemma overflow_mono (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ S) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    overflow k r S p ≤ overflow k r S q := by
  rw [overflow_eq, overflow_eq]
  exact sub_le_sub_left (cdf_mono hp hpq hq hr hk) _

private lemma gen_diff (hx : NN x) (hrk : r ≤ k) : Pos (gen k x - gen r x) := by
  intro j
  rw [coeff_sub,sub_nonneg]
  exact F_mono_r hx j hrk

/-- All boxes satisfy the capacity restriction only if the selected
box satisfies it. A lower bound on the mass of this box suffices. -/
lemma le_cdf (hx : NN x) (hs : x.sum = S) (hq : 0 ≤ q)
    (h : ∃ u ∈ x, q ≤ u) (hr : 1 ≤ r) (hrk : r ≤ k) :
    F k r x ≤ cdf k r S q := by
  obtain ⟨u,hu,hqu⟩ := h
  have hperm := List.perm_cons_erase hu
  have hw := (nn_cons.mp (hx.perm hperm)).2
  have huS := (List.single_le_sum hx u hu).trans_eq hs
  refine le_trans ?_ (cdf_mono hq hqu huS hr (hr.trans hrk))
  have he : S-u = (x.erase u).sum := by
    rw [← hs, hperm.sum_eq, sum_cons]
    ring
  rw [F, gen_perm hperm, gen_cons, cdf, he, ← full_rest]
  have hn := ((P_pos r (hx _ hu)).mul (gen_diff hw hrk)) k
  rwa [mul_sub, coeff_sub, sub_nonneg] at hn

private lemma partial_union_bound (hy : NN y) (hz : NN z) (hs : y.sum + z.sum = S)
    (hb : ∀ u ∈ y, u ≤ p) (hp : p ≤ S) (hr : 1 ≤ r) (hrk : r ≤ k) :
    (gen k z * (gen k y - gen r y)).coeff k ≤ y.length * overflow k r S p := by
  induction y generalizing z with
  | nil => simp [gen]
  | cons u y ih =>
    obtain ⟨hu,hy⟩ := nn_cons.mp hy
    obtain ⟨hup,hb⟩ := List.forall_mem_cons.mp hb
    rw [sum_cons] at hs
    have hi := ih hy (nn_cons.mpr ⟨hu,hz⟩ : NN (u::z)) (by rw [sum_cons]; linarith) hb
    have hhead : ((P k u - P r u) * gen k (y ++ z)).coeff k ≤ overflow k r S p := by
      rw [full_rest, sum_append, show y.sum+z.sum=S-u by linarith]
      exact overflow_mono hu hup hp hr (hr.trans hrk)
    have hrem := ((gen_pos k hz).mul ((pos_diff hu hrk).mul (gen_diff hy hrk))) k
    have he : gen k z * (gen k (u::y) - gen r (u::y)) =
        (P k u - P r u) * gen k (y ++ z) + gen k (u::z) * (gen k y - gen r y) -
        gen k z * ((P k u - P r u) * (gen k y - gen r y)) := by
      rw [gen_cons,gen_cons,gen_append,gen_cons]
      ring
    rw [he,coeff_sub,coeff_add,length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [hrem,hhead,hi]

/-- The weight of all overflow events is at most the sum of the
single-box bounds. This remains true even when several boxes may overflow
at once. -/
lemma union_bound (hy : NN y) (hs : y.sum = S) (hb : ∀ u ∈ y, u ≤ p)
    (hp : p ≤ S) (hr : 1 ≤ r) (hrk : r ≤ k) :
    (P k S).coeff k - F k r y ≤ y.length * overflow k r S p := by
  have h := partial_union_bound hy nn_nil (by simpa using hs : y.sum + [].sum = S) hb hp hr hrk
  rw [show gen k [] = 1 by simp [gen], one_mul, coeff_sub, full_coeff y le_rfl, hs] at h
  exact h

end KL.Binomial
end

/- ======== 52   KLBinomialTerms ======== -/

/-!
# Uniform estimates on individual binomial terms
-/

noncomputable section
namespace KL.Binomial
open Real Polynomial

variable {S a b c d : ℝ} {k r i j : ℕ}

def term (S a : ℝ) (i j : ℕ) : ℝ :=
  (a^i / (i.factorial:ℝ)) * ((S-a)^j / (j.factorial:ℝ))

lemma term_pos (ha : 0 < a) (haS : a < S) (i j : ℕ) : 0 < term S a i j := by
  unfold term
  have h := sub_pos.mpr haS
  positivity

private lemma log_term (ha : 0 < a) (haS : a < S) (i j : ℕ) :
    log (term S a i j) = (i:ℝ)*log a - log i.factorial +
      ((j:ℝ)*log (S-a) - log j.factorial) := by
  unfold term
  have h := sub_pos.mpr haS
  rw [log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_div (by positivity) (by positivity), log_pow, log_pow]

private lemma log_gain (ha : 0 < a) (haS : a < S) (hb : 0 < b) (hbS : b < S)
    (i j : ℕ) :
    (b-a) * (S*i-((i:ℝ)+j)*b) / (b*(S-b)) ≤
      log (term S b i j) - log (term S a i j) := by
  have ha' := sub_pos.mpr haS
  have hb' := sub_pos.mpr hbS
  have h₁ := log_le_sub_one_of_pos (div_pos ha hb)
  have h₂ := log_le_sub_one_of_pos (div_pos ha' hb')
  rw [log_div ha.ne' hb.ne'] at h₁
  rw [log_div ha'.ne' hb'.ne'] at h₂
  rw [log_term hb hbS, log_term ha haS]
  calc
    _ = (i:ℝ)*(1-a/b) + j*(1-(S-a)/(S-b)) := by field_simp; ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) i),
        mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) j)]

lemma term_comparison (ha : 0 < a) (haS : a < S) (hb : 0 < b) (hbS : b < S)
    (h : c * r ≤ (b-a) * (S*i-((i:ℝ)+j)*b) / (b*(S-b))) :
    exp (c*r) * term S a i j ≤ term S b i j := by
  have hp := term_pos ha haS i j
  rw [← log_le_log_iff (mul_pos (exp_pos _) hp) (term_pos hb hbS _ _),
    log_mul (exp_pos _).ne' hp.ne', log_exp]
  exact le_sub_iff_add_le.mp (h.trans (log_gain ha haS hb hbS _ _))

lemma exp_big (hc : 0 < c) (n : ℕ) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ r : ℕ, R ≤ r → (r:ℝ)+n+1 < exp (c*r) := by
  obtain ⟨R,hR⟩ := exists_nat_gt (max ((n:ℝ)+1) (4/(c*c)))
  have hp : 0 < (R:ℝ) := (show 0 < (n:ℝ)+1 by positivity).trans
    ((le_max_left _ _).trans_lt hR)
  refine ⟨R,Nat.cast_pos.mp hp,fun r hr => ?_⟩
  obtain ⟨hn,hh⟩ := max_lt_iff.mp (hR.trans_le (Nat.cast_le.mpr hr))
  have hr' := hp.trans_le (Nat.cast_le.mpr hr)
  have he := pow_div_factorial_le_exp (c*r) (mul_pos hc hr').le 2
  norm_num [Nat.factorial] at he
  have hm := mul_lt_mul_of_pos_left ((div_lt_iff₀ (mul_pos hc hc)).mp hh) hr'
  linarith only [hn,hm,he]

lemma overflow_sum (S a : ℝ) (k r : ℕ) :
    overflow k r S a =
      ∑ ij ∈ Finset.antidiagonal k, if r < ij.1 then term S a ij.1 ij.2 else 0 := by
  rw [overflow, coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have he := Finset.mem_antidiagonal.mp hij
  have hi : ij.1 ≤ k := by omega
  have hj : ij.2 ≤ k := by omega
  rw [coeff_sub, coeff_P, coeff_P, coeff_P, if_pos hi, if_pos hj]
  by_cases hr : r < ij.1
  · rw [if_pos hr, if_neg hr.not_ge, sub_zero]; rfl
  · rw [if_neg hr, if_pos (not_lt.mp hr), sub_self, zero_mul]

lemma overflow_pos (ha : 0 < a) (haS : a < S) (hrk : r < k) :
    0 < overflow k r S a := by
  rw [overflow_sum]
  apply Finset.sum_pos'
  · intro ij _
    split
    · exact (term_pos ha haS _ _).le
    · exact le_rfl
  · refine ⟨(k,0), Finset.mem_antidiagonal.mpr (Nat.add_zero k), ?_⟩
    simpa only [if_pos hrk] using term_pos ha haS k 0

lemma overflow_exp (ha : 0 < a) (hab : a < b) (hbS : b < S)
    (hkd : (k:ℝ) ≤ d*r) :
    exp ((b-a)*(S-d*b)/(b*(S-b))*r) * overflow k r S a ≤ overflow k r S b := by
  have hb := ha.trans hab
  have hS := hb.trans hbS
  rw [overflow_sum, overflow_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ij hij
  by_cases h : r < ij.1
  · rw [if_pos h, if_pos h]
    apply term_comparison ha (hab.trans hbS) hb hbS
    rw [div_mul_eq_mul_div, mul_assoc (b-a)]
    apply div_le_div_of_nonneg_right _ (mul_nonneg hb.le (sub_nonneg.mpr hbS.le))
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab.le)
    have he : (ij.1:ℝ) + ij.2 = k := by exact_mod_cast Finset.mem_antidiagonal.mp hij
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.le) hS.le,
      mul_le_mul_of_nonneg_right hkd hb.le]
  · rw [if_neg h, if_neg h, mul_zero]

lemma cdf_sum (S a : ℝ) (hrk : r ≤ k) :
    cdf k r S a = ∑ i ∈ Finset.range (r+1), term S a i (k-i) := by
  rw [cdf, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  refine Finset.sum_congr rfl (g := fun i =>
    (P r a).coeff i * (P k (S-a)).coeff (k-i)) ?_ |>.trans ?_
  · intro i hi
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    dsimp only
    rw [coeff_P,coeff_P,if_pos h,if_pos (Nat.sub_le _ _)]
    rfl
  · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrk)) ?_
    intro i _ hi
    have h : ¬ i ≤ r := by simpa [Finset.mem_range] using hi
    rw [coeff_P,if_neg h,zero_mul]

private lemma term_step (ha : 0 < a) (haS : a < S)
    (h : ((i:ℝ)+1)*(S-a) ≤ ((j:ℝ)+1)*a) :
    term S a i (j+1) ≤ term S a (i+1) j := by
  have he : term S a i (j+1) = term S a i j * ((S-a)/((j:ℝ)+1)) := by
    unfold term
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  have hf : term S a (i+1) j = term S a i j * (a/((i:ℝ)+1)) := by
    unfold term
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [he,hf]
  apply mul_le_mul_of_nonneg_left _ (term_pos ha haS i j).le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

private lemma term_le_last (ha : 0 < a) (haS : a < S) (hrk : r ≤ k)
    (h : (r:ℝ)*S ≤ k*a) (hi : i ≤ r) :
    term S a i (k-i) ≤ term S a r (k-r) := by
  have hS := ha.trans haS
  induction hi with
  | refl => exact le_rfl
  | @step r hir ih =>
    have hrs : ((r:ℝ)+1)*S ≤ k*a := by simpa using h
    have hrr : (r:ℝ)*S ≤ k*a := by linarith only [hrs,hS]
    refine (ih (by omega) hrr).trans ?_
    rw [show k-r = k-(r+1)+1 by omega]
    apply term_step ha haS
    rw [Nat.cast_sub hrk,Nat.cast_succ]
    linarith only [hrs,ha]

lemma cdf_le_last (ha : 0 < a) (haS : a < S) (hrk : r ≤ k)
    (h : (r:ℝ)*S ≤ k*a) :
    cdf k r S a ≤ ((r:ℝ)+1) * term S a r (k-r) := by
  rw [cdf_sum _ _ hrk]
  refine (Finset.sum_le_sum (g := fun _ => term S a r (k-r))
    (fun i hi => term_le_last ha haS hrk h (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).trans ?_
  simp [nsmul_eq_mul]

lemma last_le_F {y : List ℝ} (hy : NN y) (hs : y.sum = S)
    (hc : 0 ≤ c) (hcS : c ≤ S) (h : ∀ u ∈ y, u ≤ c)
    (hr : 1 ≤ r) (hrk : r ≤ k) (hkr : k ≤ 2*r) :
    term S c r (k-r) ≤ F k r y := by
  have hsc := sub_nonneg.mpr hcS
  have hx : NN [c,S-c] := by simp [hc,hsc]
  have hl : L [c,S-c] y := barrier hx hy le_rfl h (by simp; linarith)
    (fun _ ht ht' => (ht.not_ge ht').elim) (by simp; exact List.length_filter_le _ _)
  apply le_trans _ (FOrder_of_L hx hy hl r hr k)
  rw [F,gen_cons,gen_cons,show gen r [] = 1 by simp [gen],mul_one,coeff_mul]
  have he : term S c r (k-r) = (P r c).coeff r * (P r (S-c)).coeff (k-r) := by
    rw [coeff_P,coeff_P,if_pos le_rfl,if_pos (show k-r ≤ r by omega)]
    rfl
  rw [he]
  exact Finset.single_le_sum
    (f := fun ij : ℕ × ℕ => (P r c).coeff ij.1 * (P r (S-c)).coeff ij.2)
    (fun ij _ => mul_nonneg (P_pos r hc _) (P_pos r hsc _))
    (Finset.mem_antidiagonal.mpr (show (r,k-r).1 + (r,k-r).2 = k from Nat.add_sub_of_le hrk))

end KL.Binomial
end

/- ======== 53   KLBinomial ======== -/

/-!
# The low slopes detect the largest coordinate

For k > r, if a designated box of x has strictly higher mass than any
box of y, then the maximum load under x has a smaller distribution
function along every sufficiently large sample with k ≤ 2r. In the
upper-tail regime the same conclusion is uniform over varying vectors.
-/

noncomputable section
namespace KL
open Real List Binomial

/-- An exponentially large excess in the overflow probability of one
box defeats the union bound for all n boxes. -/
theorem low_uniform (n : ℕ) {S p q d : ℝ}
    (hS : 0 < S) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ S)
    (hd : 1 < d) (hdp : d*p < S) (hdq : S < d*q) :
    ∃ R : ℕ, ∀ k r : ℕ, R ≤ r → r < k → (k:ℝ) ≤ d*r →
      ∀ x y : List ℝ, NN x → NN y → x.sum = S → y.sum = S →
      (∃ u ∈ x, q ≤ u) → (∀ u ∈ y, u ≤ p) → y.length ≤ n → F k r x < F k r y := by
  have hd0 := zero_lt_one.trans hd
  have hp' : p < S/d := (lt_div_iff₀ hd0).mpr (by linarith only [hdp])
  have hq' : S/d < q := (div_lt_iff₀ hd0).mpr (by linarith only [hdq])
  obtain ⟨a,hpa,ha'⟩ := exists_between hp'
  obtain ⟨b,hab,hb'⟩ := exists_between ha'
  have ha := hp.trans_lt hpa
  have hb := ha.trans hab
  have hbS := hb'.trans (div_lt_self hS hd)
  have haS := hab.trans hbS
  have hc : 0 < (b-a)*(S-d*b)/(b*(S-b)) := by
    have hdb : d*b < S := by linarith only [(lt_div_iff₀ hd0).mp hb']
    exact div_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hdb))
      (mul_pos hb (sub_pos.mpr hbS))
  obtain ⟨R,hR,hbig⟩ := exp_big hc n
  refine ⟨R,fun k r hr hrk hkd x y hx hy hxs hys hxq hyp hyn => ?_⟩
  have hr1 := hR.trans hr
  have hX := le_cdf hx hxs hb.le (by
    obtain ⟨u,hu,hqu⟩ := hxq
    exact ⟨u,hu,(hb'.trans hq').le.trans hqu⟩) hr1 hrk.le
  have hY := union_bound hy hys hyp (hpq.le.trans hq) hr1 hrk.le
  have hlow := overflow_mono hp hpa.le haS.le hr1 (hr1.trans hrk.le)
  have hlen : (y.length:ℝ) < exp ((b-a)*(S-d*b)/(b*(S-b))*r) := by
    refine lt_of_le_of_lt (Nat.cast_le.mpr hyn) ?_
    exact lt_trans (by linarith only [Nat.cast_nonneg (α := ℝ) r]) (hbig r hr)
  have hg := (mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α := ℝ) y.length)).trans_lt
    ((mul_lt_mul_of_pos_right hlen (overflow_pos ha haS hrk)).trans_le
      (overflow_exp ha hab hbS hkd))
  rw [overflow_eq k r S b] at hg
  linarith only [hX,hY,hg]

private lemma low_remaining {S τ q : ℝ} (hτ : 0 < τ) (hτq : τ < q) (hq : q ≤ S) :
    ∃ R : ℕ, ∀ k r : ℕ, R ≤ r → r < k → k ≤ 2*r → (r:ℝ)*S < k*τ →
      ∀ x y : List ℝ, NN x → NN y → x.sum = S → y.sum = S →
      (∃ u ∈ x, q ≤ u) → (∀ u ∈ y, u ≤ τ) → F k r x < F k r y := by
  obtain ⟨b,hτb,hbq⟩ := exists_between hτq
  obtain ⟨c,hτc,hcb⟩ := exists_between hτb
  have hc := hτ.trans hτc
  have hb := hc.trans hcb
  have hbS := hbq.trans_le hq
  have hcS := hcb.trans hbS
  let C := (b-c)*(c-τ)/(c*(S-c))
  have hC : 0 < C := div_pos (mul_pos (sub_pos.mpr hcb) (sub_pos.mpr hτc))
    (mul_pos hc (sub_pos.mpr hcS))
  obtain ⟨R,hR,hbig⟩ := exp_big hC 0
  refine ⟨R,fun k r hr hrk hkr hs x y hx hy hxs hys hxq hyp => ?_⟩
  have hr1 := hR.trans hr
  have hX := le_cdf hx hxs hb.le (by
    obtain ⟨u,hu,hqu⟩ := hxq
    exact ⟨u,hu,hbq.le.trans hqu⟩) hr1 hrk.le
  have hY := last_le_F hy hys hc.le hcS.le (fun v hv => (hyp v hv).trans hτc.le)
    hr1 hrk.le hkr
  have hkb := hs.le.trans (mul_le_mul_of_nonneg_left hτb.le (Nat.cast_nonneg k))
  have h₁ : (r:ℝ)+1 < exp (C*r) := by simpa using hbig r hr
  refine (hX.trans (cdf_le_last hb hbS hrk.le hkb)).trans_lt
    ((mul_lt_mul_of_pos_right h₁ (term_pos hb hbS _ _)).trans_le
      ((term_comparison hb hbS hc hcS ?_).trans hY))
  unfold C
  rw [Nat.cast_sub hrk.le, add_sub_cancel, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (mul_pos hc (sub_pos.mpr hcS)).le
  rw [mul_assoc, show (c-b)*(S*r-(k:ℝ)*c) = (b-c)*(k*c-r*S) by ring]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hcb.le)
  linarith only [hs,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrk.le) (sub_nonneg.mpr hτc.le)]

/-- An unbounded family of samples between slopes 1 and 2 detects the
order of the largest coordinates at equal positive mass. -/
theorem low_strict {x y : List ℝ} (hx : NN x) (hy : NN y) (hs : x.sum = y.sum)
    (h : ∃ a ∈ x, 0 < a ∧ ∀ b ∈ y, b < a) :
    ∃ R : ℕ, ∀ k r : ℕ, R ≤ r → r < k → k ≤ 2*r → F k r x < F k r y := by
  obtain ⟨q,hqx,hq,h⟩ := h
  have hqS := (List.single_le_sum hx q hqx).trans_eq hs
  have hS := hq.trans_le hqS
  have hne : y ≠ [] := by
    intro he
    rw [he,sum_nil] at hS
    exact lt_irrefl _ hS
  obtain ⟨p,w,hperm,hpw⟩ := largest hne
  have hpy : p ∈ y := hperm.mem_iff.mpr mem_cons_self
  have hmax (b : ℝ) (hb : b ∈ y) : b ≤ p := by
    rcases mem_cons.mp (hperm.mem_iff.mp hb) with he | he
    · exact he.le
    · exact hpw _ he
  have hp := hy p hpy
  have hpq := h p hpy
  obtain ⟨τ,hpτ,hτq⟩ := exists_between hpq
  have hτ := hp.trans_lt hpτ
  have hτS := hτq.trans_le hqS
  let d := y.sum / τ
  have hd : 1 < d := (one_lt_div hτ).mpr hτS
  have hd0 := zero_lt_one.trans hd
  have he : d*τ = y.sum := div_mul_cancel₀ _ hτ.ne'
  have hdp := (mul_lt_mul_of_pos_left hpτ hd0).trans_eq he
  have hdq := he.symm.trans_lt (mul_lt_mul_of_pos_left hτq hd0)
  obtain ⟨R₁,h₁⟩ := low_uniform y.length hS hp hpq hqS hd hdp hdq
  obtain ⟨R₂,h₂⟩ := low_remaining hτ hτq hqS
  refine ⟨max R₁ R₂,fun k r hr hrk hkr => ?_⟩
  rcases le_or_gt (k:ℝ) (d*r) with hk | hk
  · exact h₁ k r ((le_max_left _ _).trans hr) hrk hk x y hx hy hs rfl
      ⟨q,hqx,le_rfl⟩ hmax le_rfl
  · have hgap : (r:ℝ)*y.sum < k*τ := by
      have hh := mul_lt_mul_of_pos_right hk hτ
      rw [← he]
      linarith only [hh]
    exact h₂ k r ((le_max_right _ _).trans hr) hrk hkr hgap x y hx hy hs rfl
      ⟨q,hqx,le_rfl⟩ (fun b hb => (hmax b hb).trans hpτ.le)

end KL

#print axioms KL.low_uniform
#print axioms KL.low_strict
end

/- ======== 54   KLProbLower ======== -/

/-!
# Low slopes and stability on the equal-mass slice
-/

noncomputable section
namespace KL
open List Real Set

variable {x y w : List ℝ} {n : ℕ} {D : ℕ → ℕ → Prop} {a b c α : ℝ}

/-- A sample with slope in (1,2] at arbitrarily large cutoffs
is enough to compare the largest coordinates. -/
lemma LowSamples.max (h : LowSamples D) (hx : NN x) (hy : NN y) (hs : x.sum = y.sum)
    (htest : Samples D x y) : ∀ d ∈ y, 0 < d → ∃ u ∈ x, d ≤ u := by
  intro d hd hdpos
  by_contra! hmiss
  obtain ⟨R,hR⟩ := low_strict hy hx hs.symm ⟨d,hd,hdpos,hmiss⟩
  obtain ⟨k,r,hr,hkr,hk,hD⟩ := h R
  exact (hR k r hr hkr hk).not_ge (htest k r (by omega) (by omega) hD)

theorem determines_equal_of_tests (hl : LowSamples D) (h₃ : LimitAt 3 D)
    (hd : AboveTests 3 n D) : DeterminesEqual n D := by
  intro x y hxn _ hx hy hs htest
  exact determines_equal_of_max h₃ hd hxn hx hy hs (hl.max hx hy hs htest) htest

lemma shift_mass (c a b : ℝ) (w : List ℝ) : (shift c a b w).sum = (a :: b :: w).sum := by
  simp only [shift,sum_cons]
  ring

theorem DeterminesEqual.low (h : DeterminesEqual n D) (hn : 3 ≤ n) : LowSamples D := by
  intro N
  by_contra hm
  obtain ⟨c,hc,_,hc',hsmall⟩ := finite_margin (x := [2,1]) (y := [2,1/2,1/2]) (D := D)
    (fun k r hr hk hkr _ => low_pair_strict k r hr hk hkr) N (C := 2) (by norm_num)
  let x := shift c 2 1 []
  let y := [(2:ℝ),1/2,1/2]
  have hx : NN x := shift_nn nn_nil le_rfl le_rfl hc hc'
  have hy : NN y := by norm_num [y]
  have hs : x.sum = y.sum := (shift_mass c 2 1 []).trans (by norm_num [y])
  have hS : Samples D x y := by
    intro k r hk hr hD
    rcases le_or_gt k r with hle|hgt
    · exact (mass_comparison hx hy hk hle).mpr hs.le
    rcases le_or_gt k (2*r) with htop|habove
    · have hrN : r < N := lt_of_not_ge (fun hN => hm ⟨k,r,hN,hgt,htop,hD⟩)
      exact (shift_bound nn_nil (le_refl 2) (le_refl 1) hc hc' k r hr).trans
        (hsmall k r hr hgt hrN htop hD)
    · rw [degree_bound x (by simpa [x,shift] using habove)]
      exact gen_pos r hy k
  have hxlt : ∀ u ∈ x, u < 2 := by
    simp only [x,shift,forall_mem_cons,not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    constructor <;> linarith
  have hx2 : 2 ∉ x := fun h => (hxlt 2 h).false
  have hL := h x y (show 2 ≤ n by omega) hn hx hy hs hS
  obtain ⟨u,hu,hu2⟩ := large_entry hx hL hs (by simp [x,shift]) mem_cons_self hx2
  exact (hxlt u hu).not_ge hu2.le

/-- Perturb an equal-sum contact. Only the strict tests that actually
occur in the proposed sample set are required. -/
lemma DeterminesEqual.obstruction (h : DeterminesEqual n D)
    (hx : NN (10 :: 2 :: w)) (hy : ∀ u ∈ y, 0 < u)
    (hxy : (10 :: 2 :: w).length ≤ y.length) (hyn : y.length ≤ n)
    (hcap : ∀ u ∈ y, u ≤ 8) (hs : (10 :: 2 :: w).sum = y.sum)
    (hcon : Psi (10 :: 2 :: w) 1 = Psi y 1)
    (hstrict : ∀ k r : ℕ, 1 ≤ r → r < k → k ≤ (10 :: 2 :: w).length*r →
      D k r → F k r (10 :: 2 :: w) < F k r y)
    {E : Set ℝ} (hE : IsClosed E)
    (hg : ∀ t : ℝ, 0 < t → t ≤ 9 → modalSlope y t ∈ E → Psi (10 :: 2 :: w) t < Psi y t)
    (N : ℕ) (hD : ∀ k r : ℕ, N ≤ r → 1 ≤ r → r < k → k ≤ (10 :: 2 :: w).length*r →
      D k r → (k:ℝ)/r ∈ E) : False := by
  have hw := (nn_cons.mp (nn_cons.mp hx).2).2
  have hm : 12 ≤ y.sum := by
    rw [← hs,sum_cons,sum_cons]
    linarith [List.sum_nonneg hw]
  have hS : 0 < y.sum := by linarith
  have hy0 : NN y := fun u hu => (hy u hu).le
  obtain ⟨ε,he,R,hR⟩ := off_contact_equal hx hy (by simp) hxy hcap hS hE hg
  obtain ⟨T,hT⟩ := low_uniform n (p := 8) (q := 19/2) (d := y.sum/9)
    hS (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
  have h1 : 1 < exp ε := by simpa only [exp_zero] using Real.exp_lt_exp.mpr he
  obtain ⟨c,hc,hce,hc',hsmall⟩ := finite_margin hstrict (max N (max R T)) h1
  let z := shift c 10 2 w
  have hz : NN z := shift_nn hw (by norm_num) (by norm_num) hc hc'
  have hsum : z.sum = y.sum := (shift_mass c 10 2 w).trans hs
  apply shift_fails_at_contact hcon hc hc'
  apply h z y (hxy.trans hyn) hyn hz hy0 hsum
  intro k r hk hr hd
  rcases le_or_gt k r with hle|hgt
  · exact (mass_comparison hz hy0 hk hle).mpr hsum.le
  rcases le_or_gt k ((10 :: 2 :: w).length*r) with htop|habove
  · have hb := shift_bound hw (show (2:ℝ) ≤ 10 by norm_num) (show (1:ℝ) ≤ 2 by norm_num)
      hc hc' k r hr
    rcases lt_or_ge r (max N (max R T)) with hfin|hlarge
    · exact hb.trans (hsmall k r hr hgt hfin htop hd)
    obtain ⟨hrN,hr'⟩ := max_le_iff.mp hlarge
    obtain ⟨hrR,hrT⟩ := max_le_iff.mp hr'
    rcases le_or_gt (k:ℝ) (y.sum/9*r) with hlo|hhi
    · exact (hT k r hrT hgt hlo z y hz hy0 hsum rfl
        ⟨10-(c-1),mem_cons_self,by linarith⟩ hcap hyn).le
    have hd' := hR k r hrR hr hgt.le htop (hD k r hrN hr hgt htop hd)
      ((le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr hhi.le)
    rw [mul_comm ε,Real.exp_nat_mul] at hd'
    exact hb.trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_lt_one.trans hc).le hce.le k) (gen_pos r hx k)).trans hd')
  · rw [degree_bound z habove]
    exact gen_pos r hy0 k

lemma DeterminesEqual.no_miss (h : DeterminesEqual n D) (htouch : EqualTouch x y α)
    (hxy : x.length ≤ y.length) (hyn : y.length ≤ n)
    {E : Set ℝ} (hE : IsClosed E) (ha : α ∉ E)
    (N : ℕ) (hD : ∀ k r : ℕ, N ≤ r → 1 ≤ r → r < k → k ≤ x.length*r →
      D k r → (k:ℝ)/r ∈ E) : False := by
  obtain ⟨w,rfl⟩ := htouch.shape
  exact h.obstruction htouch.nn htouch.positive hxy hyn htouch.cap htouch.equal htouch.contact
    (fun k r hr hkr htop _ => htouch.strict k r hr hkr htop) hE
    (fun t ht ht9 hm => htouch.gap t ht ht9 (fun he => ha (he ▸ hm))) N hD

end KL
#print axioms KL.LowSamples.max
#print axioms KL.DeterminesEqual.low
#print axioms KL.DeterminesEqual.no_miss
end

/- ======== 55   KLProbExamples ======== -/

/-!
# Equal-mass touching pairs with a prescribed slope

At small thresholds the triples (10,2,2) and (8,5,1) tie, and up
to threshold 10 the second wins strictly as soon as t > 1.
The second step continuously balances the tail (1,u,...,u) to its
mean v. We differentiate this entire motion, so strictness holds
even at each coefficient just above the first truncation.
-/

noncomputable section
namespace KL
open Polynomial List Set TouchAux

namespace ProbExample
set_option maxHeartbeats 700000

private lemma dP_expand {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    dP r x = X * P r x - C (x^r) * C ((r.factorial : ℝ)⁻¹) * X^(r+1) := by
  unfold dP P
  rw [Nat.sub_add_cancel hr, Finset.sum_range_succ, div_eq_mul_inv, map_mul]
  ring

/-- Strict part of the pairwise transfer derivative. -/
lemma move_II_strict {r k : ℕ} (hr : 1 ≤ r) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hk : r < k) (hk' : k ≤ 2*r) :
    0 < (dP r a * P r b - P r a * dP r b).coeff k := by
  have hb := ha.trans hab
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ k from hk)
  have hj : j < r := by omega
  have hpow : a^r * b^j < b^r * a^j := by
    have hpos : 0 < r-j := by omega
    have h := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha.le hpos.ne')
      (show 0 < a^j*b^j by positivity)
    have he (x : ℝ) : x^r = x^j * x^(r-j) := by
      rw [← pow_add, Nat.add_sub_of_le hj.le]
    rw [he a,he b]
    linarith only [h]
  rw [show dP r a * P r b - P r a * dP r b =
      X^(r+1) * (C ((r.factorial : ℝ)⁻¹) * (C (b^r) * P r a - C (a^r) * P r b)) by
    rw [dP_expand hr, dP_expand hr]
    ring]
  rw [Nat.add_comm (r+1) j, coeff_X_pow_mul, coeff_C_mul, coeff_sub,
    coeff_C_mul, coeff_C_mul, coeff_P, coeff_P, if_pos hj.le, if_pos hj.le]
  apply mul_pos (by positivity)
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
  exact div_pos (sub_pos.mpr hpow) (by positivity)

private lemma move_strict_with_others {r k : ℕ} (hr : 1 ≤ r) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {z : List ℝ} (hz : ∀ u ∈ z, 0 < u)
    (hk : r < k) (hk' : k ≤ (z.length+2)*r) :
    0 < ((dP r a * P r b - P r a * dP r b) * gen r z).coeff k := by
  let i := min k (2*r)
  have hi : r < i := by unfold i; omega
  have hj : k-i ≤ z.length*r := by
    rw [Nat.add_mul] at hk'
    unfold i
    omega
  have h1 := move_II_strict hr ha hab hi (min_le_right _ _)
  have h2 := F_pos hz hj
  have h3 := move_II hr ha.le hab.le
  have h4 := gen_pos r (show NN z from fun u hu => (hz u hu).le)
  rw [coeff_mul]
  refine lt_of_lt_of_le (mul_pos h1 h2) ?_
  exact Finset.single_le_sum
    (f := fun p : ℕ × ℕ =>
      (dP r a * P r b - P r a * dP r b).coeff p.1 * (gen r z).coeff p.2)
    (fun p _ => mul_nonneg (h3 p.1) (h4 p.2))
    (Finset.mem_antidiagonal.mpr (show (i,k-i).1+(i,k-i).2=k from
      Nat.add_sub_of_le (min_le_left _ _)))

/-- Simultaneous transfer from the largest tail entry to all the others.
The untouched positive coordinates z are included in the derivative. -/
lemma balance_strict {r k m : ℕ} {u v : ℝ} {z : List ℝ}
    (hz : ∀ w ∈ z, 0 < w) (hm : 0 < m) (hu : 0 ≤ u) (huv : u < v)
    (hs : 1 + (m:ℝ)*u = ((m:ℝ)+1)*v)
    (hr : 1 ≤ r) (hk : r < k) (hk' : k ≤ (z.length+m+1)*r) :
    F k r (z ++ 1 :: replicate m u) < F k r (z ++ replicate (m+1) v) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let M : ℝ := ((l+1:ℕ):ℝ)
  have hM : 0 < M := by unfold M; positivity
  let δ := v-u
  have hd : 0 < δ := sub_pos.mpr huv
  have he : 1 - M*δ = v := by unfold δ M; linarith only [hs]
  let a (s : ℝ) := u+s
  let b (s : ℝ) := 1-M*s
  let f (s : ℝ) := gen r z * (P r (b s) * P r (a s)^(l+1))
  let g (s : ℝ) := C M * ((dP r (a s) * P r (b s) - P r (a s) * dP r (b s)) *
    gen r (z ++ replicate l (a s)))
  have hder (s : ℝ) : CoeffDeriv f (g s) s := by
    have hz' : CoeffDeriv (fun _ => gen r z) 0 s := by
      intro i
      rw [coeff_zero]
      exact hasDerivAt_const s _
    have ha : HasDerivAt a 1 s := (hasDerivAt_id' s).const_add u
    have hb : HasDerivAt b (-M) s := by
      simpa using (((hasDerivAt_id' s).const_mul M).const_sub 1)
    have hh := hz'.mul ((coeffDeriv_P hr hb).mul ((coeffDeriv_P hr ha).pow_succ l))
    unfold f g M
    convert hh using 1
    simp only [gen_append, gen_repl, map_neg, map_one, pow_succ, M]
    ring
  have inc : StrictMonoOn (fun s => (f s).coeff k) (Icc 0 δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s _ => (hder s k).continuousAt.continuousWithinAt)
    intro s hs'
    rw [(hder s k).deriv]
    rw [interior_Icc] at hs'
    have ha : 0 < a s := add_pos_of_nonneg_of_pos hu hs'.1
    have hab : a s < b s := by
      have hs1 : a s < v := by unfold a; linarith only [hs'.2,show δ=v-u by rfl]
      unfold b
      linarith only [hs1, he, mul_lt_mul_of_pos_left hs'.2 hM]
    have hoth : ∀ w ∈ z ++ replicate l (a s), 0 < w := by
      intro w hw
      rcases mem_append.mp hw with hw|hw
      · exact hz w hw
      rw [(mem_replicate.mp hw).2]
      exact ha
    unfold g
    rw [coeff_C_mul]
    apply mul_pos hM
    apply move_strict_with_others hr ha hab hoth hk
    simpa only [length_append,length_replicate,Nat.add_assoc] using hk'
  have h := inc (left_mem_Icc.mpr hd.le) (right_mem_Icc.mpr hd.le) hd
  have ha : a δ = v := by unfold a δ; ring
  have hb : b δ = v := he
  simpa only [f,F,gen_append,gen_cons,gen_repl,ha,hb,show a 0 = u by simp [a],
    show b 0 = 1 by simp [b],pow_succ' (P r v) (l+1)] using h

private lemma h4 : Real.log 4 = Real.log 2 + Real.log 2 := by
  rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  norm_num

private lemma logprod :
    Real.log 10 + Real.log 2 + Real.log 2 = Real.log 8 + Real.log 5 := by
  rw [← Real.log_mul (by norm_num : (10:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    ← Real.log_mul (by norm_num : (10:ℝ)*2 ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    ← Real.log_mul (by norm_num : (8:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0)]
  norm_num

private lemma head_formula {t : ℝ} (ht : 0 < t) (ht' : t ≤ 5) :
    psi t 8 + psi t 5 - psi t 10 = t * (1 + Real.log 4 - Real.log t) := by
  rw [psi_log ht (by linarith : t ≤ 8), psi_log ht ht',
    psi_log ht (by linarith : t ≤ 10),h4]
  linarith only [congrArg (fun x : ℝ => t*x) logprod]

lemma head_eq {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    psi t 10 + psi t 2 + psi t 2 = psi t 8 + psi t 5 + psi t 1 := by
  have hf := head_formula ht (show t ≤ 5 by linarith)
  rw [h4] at hf
  rw [psi_log ht (by linarith : t ≤ 2), psi_log ht ht', Real.log_one]
  linarith only [hf]

lemma head_gap {t : ℝ} (ht1 : 1 < t) (ht10 : t < 10) :
    psi t 10 + psi t 2 + psi t 2 < psi t 8 + psi t 5 + psi t 1 := by
  have ht := zero_lt_one.trans ht1
  rw [show psi t 1 = 1 by simp [psi,ht1.le]]
  rcases le_or_gt t 2 with h2|h2
  · have hf := head_formula ht (show t ≤ 5 by linarith)
    have hl := Real.log_lt_sub_one_of_pos (div_pos one_pos ht) ((div_lt_one ht).mpr ht1).ne
    rw [Real.log_div one_ne_zero ht.ne', Real.log_one] at hl
    have hh := mul_lt_mul_of_pos_left hl ht
    rw [mul_sub t (1/t), mul_div_cancel₀ _ ht.ne'] at hh
    rw [h4] at hf
    rw [psi_log ht h2]
    linarith only [hh,hf]
  rw [show psi t 2 = 2 by simp [psi,h2.le]]
  rcases le_or_gt t 5 with h5|h5
  · have hf := head_formula ht h5
    have hl := Real.log_le_sub_one_of_pos (div_pos ht (by norm_num : (0:ℝ) < 4))
    rw [Real.log_div ht.ne' (by norm_num)] at hl
    have hp := mul_pos (sub_pos.mpr h2) (show 0 < 6-t by linarith)
    linarith only [hp, hf, mul_le_mul_of_nonneg_left hl ht.le]
  rw [show psi t 5 = 5 by simp [psi,h5.le]]
  rcases le_or_gt t 8 with h8|h8
  · have hl := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 10/8)
      (by norm_num : (10:ℝ)/8 ≠ 1)
    rw [Real.log_div (by norm_num) (by norm_num)] at hl
    rw [psi_log ht ht10.le, psi_log ht h8]
    linarith only [h8,mul_lt_mul_of_pos_left hl ht]
  rw [show psi t 8 = 8 by simp [psi,h8.le]]
  linarith only [psi_lt ht ht10]

lemma head_order : FOrder [10,2,2] [8,5,1] := by
  apply FOrder_of_L (by norm_num) (by norm_num)
  rw [L_triple_same_sum (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

lemma slope_one {m : ℕ} {v : ℝ} (hv : v < 1) :
    modalSlope (8 :: 5 :: replicate (m+1) v) 1 = 2+((m:ℝ)+1)*v := by
  simp only [modalSlope, map_cons, map_replicate, sum_cons, sum_replicate,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, div_one, min_eq_left hv.le,
    min_eq_right (show (1:ℝ) ≤ 8 by norm_num), min_eq_right (show (1:ℝ) ≤ 5 by norm_num)]
  ring

lemma positive_equal_touch {m : ℕ} {u v α : ℝ}
    (hm : 0 < m) (hu : 0 ≤ u) (huv : u < v) (hv : v < 1)
    (hs : 1 + (m:ℝ)*u = ((m:ℝ)+1)*v) (ha : α = 2+((m:ℝ)+1)*v) :
    EqualTouch (10 :: 2 :: 2 :: replicate m u) (8 :: 5 :: replicate (m+1) v) α := by
  have hu1 := huv.trans hv
  have hv0 := hu.trans_lt huv
  have hnn := NN.repl hu m
  refine ⟨⟨_,rfl⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [hnn]
  · intro b hb
    simp only [mem_cons] at hb
    rcases hb with rfl|rfl|hb
    · norm_num
    · norm_num
    rw [(mem_replicate.mp hb).2]
    exact hv0
  · intro b hb
    simp only [mem_cons] at hb
    rcases hb with rfl|rfl|hb
    · exact le_rfl
    · norm_num
    rw [(mem_replicate.mp hb).2]
    linarith
  · simp only [sum_cons,sum_replicate,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    linarith only [hs]
  · simp only [psi_cons,psi_repl,Nat.cast_add,Nat.cast_one]
    linarith only [head_eq one_pos le_rfl, tail_eq le_rfl hu1 hv hs]
  · intro t ht ht9 hne
    have ht1 : t ≠ 1 := by
      rintro rfl
      exact hne ((slope_one hv).trans ha.symm)
    simp only [psi_cons,psi_repl,Nat.cast_add,Nat.cast_one]
    rcases lt_or_gt_of_ne ht1 with h|h
    · linarith only [head_eq ht h.le, tail_gap ht h hv hs]
    linarith only [head_gap h (show t < 10 by linarith), tail_eq h.le hu1 hv hs]
  · intro k r hr hk hk'
    have hkr : k ≤ (([8,5] : List ℝ).length+m+1)*r := by
      simp only [length_cons,length_nil,length_replicate] at hk' ⊢
      rwa [show 0+1+1+m+1 = m+1+1+1 by omega]
    exact ((head_order.append hnn) r hr k).trans_lt
      (balance_strict (z := [8,5]) (by norm_num) hm hu huv hs hr hk hkr)

end ProbExample

open ProbExample in
theorem interior_equal_touch {n : ℕ} (hn : 4 ≤ n) {α : ℝ} (ha : 3 < α) (hb : α < n) :
    ∃ x y : List ℝ, x.length = n ∧ y.length = n ∧ EqualTouch x y α := by
  let m := n-3
  have hm : 0 < m := by unfold m; omega
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have he : (m:ℝ)+3 = n := by exact_mod_cast (show m+3=n by unfold m; omega)
  let u := (α-3)/(m:ℝ)
  let v := (α-2)/((m:ℝ)+1)
  have hu : 0 < u := div_pos (sub_pos.mpr ha) hm'
  have hv : v < 1 := (div_lt_one (by positivity)).mpr (by linarith only [hb,he])
  have hmu : (m:ℝ)*u = α-3 := mul_div_cancel₀ _ hm'.ne'
  have hmv : ((m:ℝ)+1)*v = α-2 := mul_div_cancel₀ _ (by positivity)
  have huv : u < v := by
    apply (mul_lt_mul_iff_right₀ hm').mp
    linarith only [hv,hmu,hmv]
  have h := positive_equal_touch (α := α) hm hu.le huv hv
    (by linarith only [hmu,hmv]) (by linarith only [hmv])
  refine ⟨_,_,?_,?_,h⟩ <;> simp [m] <;> omega

open ProbExample in
theorem boundary_equal_touch :
    ∃ x y : List ℝ, x.length = 3 ∧ y.length = 4 ∧ EqualTouch x y 3 := by
  have h : EqualTouch [10,2,2,0] [8,5,1/2,1/2] 3 :=
    positive_equal_touch (m := 1) (u := 0) (v := 1/2)
      (by decide) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨[10,2,2],[8,5,1/2,1/2], rfl, rfl, ⟨_,rfl⟩, by norm_num, h.positive, h.cap,
    by norm_num, ?_, ?_, ?_⟩
  · simpa [Psi,show psi 1 0 = 0 by norm_num [psi]] using h.contact
  · intro t ht h9 hs
    simpa [Psi, show psi t 0 = 0 by simp [psi,ht.le]] using h.gap t ht h9 hs
  · intro k r hr hk hk'
    have hkr : k ≤ [10,2,2,0].length*r := by
      change k ≤ 3*r at hk'
      change k ≤ 4*r
      omega
    simpa [F,gen,P_zero] using h.strict k r hr hk hkr

#print axioms ProbExample.balance_strict
#print axioms interior_equal_touch
#print axioms boundary_equal_touch

end KL
end

/- ======== 56   KLProbSharp ======== -/

/-! # Sharp sampling for comparisons at equal mass -/

noncomputable section
namespace KL
open List Set

variable {D : ℕ → ℕ → Prop} {n : ℕ}

theorem DeterminesEqual.boundary (h : DeterminesEqual n D) (hn : 4 ≤ n) : LimitAt 3 D := by
  intro a ha ha3 N
  by_contra hmiss
  obtain ⟨x,y,hx,hy,htouch⟩ := boundary_equal_touch
  refine h.no_miss htouch (by omega) (by omega) (E := Iic a) isClosed_Iic
    (not_le.mpr ha3) N ?_
  intro k r hrN hr _ hkr hD
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  apply (div_le_iff₀ hr0).mpr
  apply le_of_not_gt
  intro hlt
  rw [hx] at hkr
  exact hmiss ⟨k,r,hrN,hlt,by exact_mod_cast hkr,hD⟩

theorem DeterminesEqual.interior (h : DeterminesEqual n D) (hn : 4 ≤ n) : AboveTests 3 n D := by
  intro a b ha hab hb N
  by_contra hmiss
  obtain ⟨α,haα,hαb⟩ := exists_between hab
  obtain ⟨x,y,hx,hy,htouch⟩ := interior_equal_touch hn (ha.trans haα) (hαb.trans_le hb)
  refine h.no_miss htouch (by omega) hy.le (E := (Ioo a b)ᶜ)
    isOpen_Ioo.isClosed_compl (not_not.mpr ⟨haα,hαb⟩) N ?_
  intro k r hrN hr _ _ hD hinside
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  exact hmiss ⟨k,r,hrN,(lt_div_iff₀ hr0).mp hinside.1,(div_lt_iff₀ hr0).mp hinside.2,hD⟩

theorem sharp_equal_sampling (hn : 4 ≤ n) (D : ℕ → ℕ → Prop) :
    DeterminesEqual n D ↔ LowSamples D ∧ LimitAt 3 D ∧ AboveTests 3 n D :=
  ⟨fun h => ⟨h.low (by omega),h.boundary hn,h.interior hn⟩,
    fun ⟨hm,hb,hi⟩ => determines_equal_of_tests hm hb hi⟩


end KL

#print axioms KL.sharp_equal_sampling
end

/- ======== 57   KLProbNorm ======== -/

/-!
# A characterization using probabilities alone

Normalize and pad with zeros. The exact-dimension theorem below uses
only the probabilities of a maximum load event in a finite experiment.
-/

noncomputable section
namespace KL
open List

variable {D : ℕ → ℕ → Prop} {n : ℕ}

lemma realizes_vector {x : List ℝ} (hn : x.length = n) (hx : NN x) (hs : x.sum = 1) :
    ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ofFn p = x := by
  subst n
  refine ⟨x.get,fun i => hx _ (get_mem _ _),?_,ofFn_get _⟩
  rw [← sum_ofFn,ofFn_get,hs]

def DeterminesProbability (n : ℕ) (D : ℕ → ℕ → Prop) : Prop :=
  ∀ p q : Fin n → ℝ, (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → (∑ i, p i) = 1 → (∑ i, q i) = 1 →
    ((∀ k r : ℕ, occupancy p k r ≤ occupancy q k r) ↔
      ∀ k r : ℕ, 1 ≤ k → 1 ≤ r → D k r → occupancy p k r ≤ occupancy q k r)

/-- Coefficient comparisons are homogeneous. A failure on any
equal-mass slice of dimension at most n transfers to the simplex. -/
theorem determines_probability_iff : DeterminesProbability n D ↔ DeterminesEqual n D := by
  constructor
  · intro h x y hxn hyn hx hy hs ht
    rcases (sum_nonneg hx).eq_or_lt with hz|hp
    · intro t hpos
      exact (Psi_sumBound x hpos).trans (hz.ge.trans (Psi_nonneg hy hpos))
    let c := x.sum⁻¹
    have hc : 0 < c := inv_pos.mpr hp
    let X := scale c x ++ replicate (n-x.length) (0:ℝ)
    let Y := scale c y ++ replicate (n-y.length) (0:ℝ)
    have hnX : X.length = n := by simp [X,scale,Nat.add_sub_of_le hxn]
    have hnY : Y.length = n := by simp [Y,scale,Nat.add_sub_of_le hyn]
    have hX : NN X := nn_append.mpr ⟨scale_nn hx hc.le,NN.repl le_rfl _⟩
    have hY : NN Y := nn_append.mpr ⟨scale_nn hy hc.le,NN.repl le_rfl _⟩
    have hsum (u : List ℝ) : (scale c u).sum = c*u.sum := by
      simpa [scale] using List.sum_map_mul_left u id c
    have hsX : X.sum = 1 := by simp [X,hsum,c,inv_mul_cancel₀ hp.ne']
    have hsY : Y.sum = 1 := by simp [Y,hsum,← hs,c,inv_mul_cancel₀ hp.ne']
    obtain ⟨p,hp0,hps,hpX⟩ := realizes_vector hnX hX hsX
    obtain ⟨q,hq0,hqs,hqY⟩ := realizes_vector hnY hY hsY
    have he (k r : ℕ) : occupancy p k r ≤ occupancy q k r ↔ F k r x ≤ F k r y := by
      rw [occupancy_le_iff,hpX,hqY]
      simp only [X,Y,append_zero_F,scale_F]
      exact mul_le_mul_iff_right₀ (pow_pos hc _)
    have hall := (h p q hp0 hq0 hps hqs).mpr
      (fun k r hk hr hd => (he k r).mpr (ht k r hk hr hd))
    exact L_of_FOrder hx hy (fun r _ k => (he k r).mp (hall k r))
  · intro h p q hp hq hps hqs
    constructor
    · exact fun hall k r _ _ _ => hall k r
    intro ht
    apply (occupancy_all_iff hp hq).mpr
    apply h _ _ (length_ofFn.le) (length_ofFn.le) (nn_vector hp) (nn_vector hq)
    · rw [sum_ofFn,sum_ofFn,hps,hqs]
    · exact fun k r hk hr hd => (occupancy_le_iff p q k r).mp (ht k r hk hr hd)

theorem exact_probability_criterion (hn : 4 ≤ n) (D : ℕ → ℕ → Prop) :
    (∀ p q : Fin n → ℝ, (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
      (∑ i, p i) = 1 → (∑ i, q i) = 1 →
      ((∀ k r : ℕ, occupancy p k r ≤ occupancy q k r) ↔
        ∀ k r : ℕ, 1 ≤ k → 1 ≤ r → D k r → occupancy p k r ≤ occupancy q k r)) ↔
    (∀ N : ℕ, ∃ k r : ℕ, N ≤ r ∧ r < k ∧ k ≤ 2*r ∧ D k r) ∧
    (∀ a : ℝ, 0 < a → a < 3 → ∀ N : ℕ, ∃ k r : ℕ, N ≤ r ∧
      a * r < (k:ℝ) ∧ (k:ℝ) ≤ 3*r ∧ D k r) ∧
    (∀ a b : ℝ, 3 < a → a < b → b ≤ (n:ℝ) → ∀ N : ℕ, ∃ k r : ℕ,
      N ≤ r ∧ a * r < (k:ℝ) ∧ (k:ℝ) < b * r ∧ D k r) :=
  determines_probability_iff.trans (sharp_equal_sampling hn D)

end KL

#check KL.exact_probability_criterion
#print axioms KL.determines_probability_iff
#print axioms KL.exact_probability_criterion
end

/- ======== 58   KLProbTwo ======== -/

/-!
# Exact sampling on equal-mass slices of dimension at most two

In dimension two any one comparison strictly above the single-factor
cutoff, up to the degree of the product, is sufficient.
-/

noncomputable section
namespace KL
open Polynomial List Set

/-- A transfer towards equality strictly increases every coefficient
in the nontrivial range of the two-variable product. -/
lemma order2_strict {a b δ : ℝ} {k r : ℕ} (ha : 0 ≤ a) (hd : 0 < δ)
    (h : a+δ ≤ b-δ) (hk : r < k) (hkr : k ≤ 2*r) :
    F k r [a,b] < F k r [a+δ,b-δ] := by
  have hr : 1 ≤ r := by omega
  let f (s : ℝ) := P r (a+s) * P r (b-s)
  let g (s : ℝ) := dP r (a+s) * P r (b-s) - P r (a+s) * dP r (b-s)
  have hder (s : ℝ) : CoeffDeriv f (g s) s := by
    have hh := (coeffDeriv_P hr ((hasDerivAt_id' s).const_add a)).mul
      (coeffDeriv_P hr ((hasDerivAt_id' s).const_sub b))
    simpa [f,g,sub_eq_add_neg] using hh
  have hm : StrictMonoOn (fun s => (f s).coeff k) (Icc 0 δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s _ => (hder s k).continuousAt.continuousWithinAt)
    intro s hs
    rw [(hder s k).deriv]
    rw [interior_Icc] at hs
    exact ProbExample.move_II_strict hr (add_pos_of_nonneg_of_pos ha hs.1)
      (by linarith only [h,hs.2] : a+s < b-s) hk hkr
  simpa [F,gen,f] using hm (left_mem_Icc.mpr hd.le) (right_mem_Icc.mpr hd.le) hd

private lemma ordered_pair {x : List ℝ} (hx : NN x) (hl : x.length ≤ 2) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ x.sum = a+b ∧ ∀ k r, F k r x = F k r [a,b] := by
  match x with
  | [] => exact ⟨0,0,le_rfl,le_rfl,by simp,fun k r => by simp [F,gen,P_zero]⟩
  | [u] => exact ⟨0,u,le_rfl,hx u mem_cons_self,by simp,fun k r => by simp [F,gen,P_zero]⟩
  | [u,v] =>
    rcases le_total u v with hu | hv
    · exact ⟨u,v,hx u mem_cons_self,hu,by simp,fun _ _ => rfl⟩
    · exact ⟨v,u,hx v (by simp),hv,by simp [add_comm],fun _ _ => by simp [F,gen,mul_comm]⟩
  | _::_::_::_ => simp at hl

lemma equal_sampling_small (D : ℕ → ℕ → Prop) {n : ℕ} (hn : n ≤ 1) :
    DeterminesEqual n D := by
  intro x y hl _ hx hy hs _
  exact barrier hx hy le_rfl (M := y.sum) (List.single_le_sum hy) hs.le
    (fun _ ht ht' => (ht.not_ge ht').elim) ((List.length_filter_le _ _).trans (hl.trans hn))

theorem equal_sampling_zero (D : ℕ → ℕ → Prop) : DeterminesEqual 0 D :=
  equal_sampling_small D (by decide)

theorem equal_sampling_one (D : ℕ → ℕ → Prop) : DeterminesEqual 1 D :=
  equal_sampling_small D le_rfl

theorem equal_sampling_two (D : ℕ → ℕ → Prop) :
    DeterminesEqual 2 D ↔ ∃ k r : ℕ, r < k ∧ k ≤ 2*r ∧ D k r := by
  constructor
  · intro hh
    by_contra! hn
    have hs : Samples D [1,1] [2] := by
      intro k r hk hr ht
      rcases le_or_gt k r with h | h
      · exact (mass_comparison (by norm_num) (by norm_num) hk h).mpr (by norm_num)
      · have ht' : 2*r < k := lt_of_not_ge (fun hkr => hn k r h hkr ht)
        rw [degree_bound [1,1] (r := r) (k := k) ht']
        exact gen_pos r (by norm_num : NN [2]) k
    have hL := hh [1,1] [2] (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num) hs
    have h := large_entry (by norm_num) hL (by norm_num) (by simp)
      (M := 2) (by simp) (by norm_num)
    norm_num at h
  · rintro ⟨k,r,hrk,hkr,hD⟩ x y hlx hly hx hy hs ht
    obtain ⟨a,b,ha,hab,hxsum,hFx⟩ := ordered_pair hx hlx
    obtain ⟨c,d,hc,hcd,hysum,hFy⟩ := ordered_pair hy hly
    have he : a+b = c+d := hxsum.symm.trans (hs.trans hysum)
    have hle : a ≤ c := by
      by_contra! hca
      have hlt := order2_strict (b := d) (δ := a-c) hc (sub_pos.mpr hca)
        (by linarith only [hab,he]) hrk hkr
      rw [show c+(a-c) = a by ring, show d-(a-c)=b by linarith only [he]] at hlt
      have ht' := ht k r (by omega) (by omega) hD
      rw [hFx,hFy] at ht'
      exact hlt.not_ge ht'
    have hm := order2 (c := b) (δ := c-a) ha (sub_nonneg.mpr hle)
      (by linarith only [hcd,he])
    rw [show a+(c-a)=c by ring,show b-(c-a)=d by linarith only [he]] at hm
    apply L_of_FOrder hx hy
    intro s hs' j
    rw [hFx,hFy]
    exact hm _ hs' j

end KL

#print axioms KL.order2_strict
#print axioms KL.equal_sampling_zero
#print axioms KL.equal_sampling_one
#print axioms KL.equal_sampling_two
end

/- ======== 59   KLThreeStrict ======== -/

/-!
# Every intermediate coefficient increases strictly for (10,2,2) to (8,5,1)

For the strict version of move IV, one off-diagonal term on each
intermediate antidiagonal is positive. All other terms remain nonnegative.
Only a short motion is needed. The remaining comparison follows from the
equal-mass three-coordinate characterization.
-/

noncomputable section
namespace KL
open Polynomial Set

set_option maxHeartbeats 1000000

theorem three_gap (t : ℝ) (ht : 1 < t) (ht9 : t ≤ 9) :
    Psi [10,2,2] t < Psi [8,5,1] t := by
  simpa [Psi,add_assoc] using ProbExample.head_gap ht (show t < 10 by linarith)

namespace TripleStrict

private lemma power_strict {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    0 < (c^m-b^m)*a^n + (b^m-a^m)*c^n - (c^m-a^m)*b^n := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hratio : 1 < (n:ℝ)/m := (one_lt_div hm').mpr (by exact_mod_cast hmn)
  have hs := (strictConvexOn_rpow hratio).secant_strict_mono_aux1
    (show a^m ∈ Set.Ici (0:ℝ) from (pow_pos ha _).le)
    (show c^m ∈ Set.Ici (0:ℝ) from (pow_pos hc _).le)
    (pow_lt_pow_left₀ hab ha.le hm.ne') (pow_lt_pow_left₀ hbc hb.le hm.ne')
  have he (x : ℝ) (hx : 0 ≤ x) : (x^m)^((n:ℝ)/m) = x^n := by
    rw [← Real.rpow_natCast_mul hx,mul_div_cancel₀ _ hm'.ne',Real.rpow_natCast]
  simpa only [he a ha.le,he b hb.le,he c hc.le] using sub_pos.mpr hs

private lemma minor_strict {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    0 < a^k*(b^i*c^j-b^j*c^i) + b^k*(c^i*a^j-c^j*a^i) + c^k*(a^i*b^j-a^j*b^i) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (hij.trans hjk).le
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hij.le
  have hm : 0 < m := by omega
  have hmn : m < n := by omega
  have hb := ha.trans hab
  have hc := hb.trans hbc
  calc
    0 < a^i*b^i*c^i * ((c^m-b^m)*a^n + (b^m-a^m)*c^n - (c^m-a^m)*b^n) :=
      mul_pos (by positivity) (power_strict ha hab hbc hm hmn)
    _ = _ := by simp only [pow_add]; ring

private lemma triangle_strict {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    {r i j : ℕ} (hij : i < j) (hj : j ≤ r) :
    0 < triangle r a b c i j := by
  simp only [triangle,bracket_eq r _ _ (hij.le.trans hj) hj, ← mul_div_assoc, ← add_div]
  exact div_pos (minor_strict ha hab hbc hij (Nat.lt_succ_of_le hj)) (by positivity)

private lemma cyclic_strict {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    {r k : ℕ} (hr : 1 ≤ r) (hk : 0 < k) (hk' : k < 2*r) :
    0 < (cyclic r a b c).coeff k := by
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
  apply pos_of_mul_pos_right _ (by norm_num : (0:ℝ) ≤ 2)
  rw [h]
  apply Finset.sum_pos'
  · exact fun ij _ => signed_nonneg _ (triangle_nonneg r ha.le hab.le hbc.le)
      (triangle_swap r a b c) ij.1 ij.2
  let i := k-r
  let j := min k r
  have hij : i < j := by unfold i j; omega
  refine ⟨(i,j), Finset.mem_antidiagonal.mpr (show i+j=k by unfold i j; omega), ?_⟩
  exact mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hij))
    (triangle_strict ha hab hbc hij (min_le_right _ _))

lemma move_IV_strict {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    {r k : ℕ} (hr : 1 ≤ r) (hk : r < k) (hk' : k < 3*r) :
    0 < (C (-a*(c-b)) * dP r a * P r b * P r c +
         C (b*(c-a)) * P r a * dP r b * P r c +
         C (-c*(b-a)) * P r a * P r b * dP r c).coeff k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk.le
  rw [move_IV_eq hr, Nat.add_comm r l, coeff_X_pow_mul, coeff_C_mul]
  exact mul_pos (by positivity) (cyclic_strict ha hab hbc hr (by omega) (by omega))

private def direction (r : ℕ) (a b c : ℝ) :=
  C ((a*(c-b))⁻¹) *
    (C (-a*(c-b)) * dP r a * P r b * P r c +
     C (b*(c-a)) * P r a * dP r b * P r c +
     C (-c*(b-a)) * P r a * P r b * dP r c)

private lemma motion_deriv {A B W : ℝ → ℝ} {t : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (ha : 0 < A t) (hbc : B t < W t)
    (hA : HasDerivAt A (-1) t)
    (hB : HasDerivAt B (B t*(W t-A t)/(A t*(W t-B t))) t)
    (hW : HasDerivAt W (-W t*(B t-A t)/(A t*(W t-B t))) t) :
    CoeffDeriv (fun s => P r (A s) * P r (B s) * P r (W s))
      (direction r (A t) (B t) (W t)) t := by
  have hd := mul_pos ha (sub_pos.mpr hbc)
  have hh := ((coeffDeriv_P hr hA).mul (coeffDeriv_P hr hB)).mul (coeffDeriv_P hr hW)
  have he : C (-1:ℝ) = C ((A t*(W t-B t))⁻¹) * C (-A t*(W t-B t)) := by
    rw [← map_mul, neg_mul, mul_neg, inv_mul_cancel₀ hd.ne']
  convert hh using 1
  unfold direction
  rw [he, div_eq_mul_inv, div_eq_mul_inv, map_mul, map_mul]
  simp only [map_mul,map_neg]
  ring

private lemma local_strict {B W : ℝ → ℝ} {δ : ℝ} {k r : ℕ}
    (hr : 1 ≤ r) (hrk : r < k) (hkr : k < 3*r)
    (hd : 0 < δ) (hd' : δ < 2) (hB : B 0 = 2) (hW : W 0 = 10)
    (h : ∀ t ∈ Icc (0:ℝ) δ, 2 ≤ B t ∧ B t < W t ∧
      HasDerivAt B (B t*(W t-(2-t))/((2-t)*(W t-B t))) t ∧
      HasDerivAt W (-W t*(B t-(2-t))/((2-t)*(W t-B t))) t) :
    F k r [10,2,2] < F k r [W δ,B δ,2-δ] := by
  let f (s : ℝ) := P r (2-s) * P r (B s) * P r (W s)
  have hpos (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) : 0 < 2-t :=
    sub_pos.mpr (ht.2.trans_lt hd')
  have hder (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) :
      CoeffDeriv f (direction r (2-t) (B t) (W t)) t := by
    obtain ⟨_,hbc,hb,hc⟩ := h t ht
    exact motion_deriv (A := fun s => 2-s) hr (hpos t ht) hbc
      ((hasDerivAt_id' t).const_sub 2) hb hc
  have hi : StrictMonoOn (fun s => (f s).coeff k) (Icc 0 δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hder t ht k).continuousAt.continuousWithinAt)
    intro t ht
    have ht' := interior_subset ht
    rw [(hder t ht' k).deriv,direction,coeff_C_mul]
    rw [interior_Icc] at ht
    obtain ⟨hb,hbc,_⟩ := h t ht'
    exact mul_pos (inv_pos.mpr (mul_pos (hpos t ht') (sub_pos.mpr hbc)))
      (move_IV_strict (hpos t ht') (by linarith only [hb,ht.1]) hbc hr hrk hkr)
  have hlt := hi (left_mem_Icc.mpr hd.le) (right_mem_Icc.mpr hd.le) hd
  simpa [f,hB,hW,F,gen,mul_assoc,mul_comm,mul_left_comm] using hlt

end TripleStrict

theorem three_strict (k r : ℕ) (hr : 1 ≤ r) (hrk : r < k) (hkr : k < 3*r) :
    F k r [10,2,2] < F k r [8,5,1] := by
  obtain ⟨B,W,δ,hd,hd',hB,hW,h⟩ := flow3 (a := 2) (b := 2) (M := 8) (c := 10) (m := 1)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by decide)
  simp only [Nat.cast_one,one_mul,neg_one_mul,pow_one] at h
  have hlt : F k r [10,2,2] < F k r [W δ,B δ,2-δ] := by
    apply TripleStrict.local_strict hr hrk hkr hd hd' hB hW
    intro t ht
    obtain ⟨hb,hb8,hc8,_,_,hb',hc',_⟩ := h t ht
    exact ⟨hb,hb8.trans hc8,hb',hc'⟩
  obtain ⟨hb,hb8,hc8,hs,hp,_⟩ := h δ (right_mem_Icc.mpr hd.le)
  have ha := sub_pos.mpr hd'
  have hp' : W δ * B δ * (2-δ) = 8*5*1 := by
    rw [mul_comm (W δ),hp,mul_assoc,div_mul_cancel₀ _ ha.ne']
    norm_num
  have hL : L [W δ,B δ,2-δ] [8,5,1] := by
    apply (L_triple_same_sum ha.le (by linarith) (hb8.trans hc8).le
      (by norm_num) (by norm_num) (by norm_num) (by linarith only [hs])).mpr
    exact ⟨hc8.le,hp'.le⟩
  have hx : NN [W δ,B δ,2-δ] := by
    simp only [nn_cons,nn_nil,and_true]
    exact ⟨by linarith,by linarith,ha.le⟩
  exact hlt.trans_le (FOrder_of_L hx (by norm_num) hL r hr k)

end KL

#print axioms KL.three_strict
#print axioms KL.three_gap
end

/- ======== 60   KLProbThree ======== -/

/-! # All exceptional dimensions on the probability simplex -/

noncomputable section
namespace KL
open List Triple Set

variable {x y : List ℝ} {D : ℕ → ℕ → Prop}

lemma Triple.top_iff {z : ℝ} : top x ≤ z ↔ 0 ≤ z ∧ ∀ u ∈ x, u ≤ z := by
  induction x with
  | nil => simp [top]
  | cons u x ih =>
    change max u (top x) ≤ z ↔ _
    rw [max_le_iff,ih,forall_mem_cons]
    tauto

lemma top_test_prod {r : ℕ} (hr : 1 ≤ r)
    (hx : NN x) (hy : NN y) (hxn : x.length ≤ 3) (hyn : y.length ≤ 3)
    (ht : F (3*r) r x ≤ F (3*r) r y) : (pad x).prod ≤ (pad y).prod := by
  have hX : NN (pad x) := nn_append.mpr ⟨hx,NN.repl le_rfl _⟩
  have hY : NN (pad y) := nn_append.mpr ⟨hy,NN.repl le_rfl _⟩
  have hnx : (pad x).length = 3 := by simp [pad,Nat.add_sub_of_le hxn]
  have hny : (pad y).length = 3 := by simp [pad,Nat.add_sub_of_le hyn]
  have ht' : F (3*r) r (pad x) ≤ F (3*r) r (pad y) := by
    simpa only [pad,append_zero_F] using ht
  exact (top_comparison hX hY hnx hny hr).mp ht'

theorem equal_sampling_three (D : ℕ → ℕ → Prop) :
    DeterminesEqual 3 D ↔ LowSamples D ∧ (LimitAt 3 D ∨ ∃ r : ℕ, 1 ≤ r ∧ D (3*r) r) := by
  constructor
  · intro h
    refine ⟨h.low le_rfl,?_⟩
    apply or_iff_not_imp_right.mpr
    intro htop a ha ha3 N
    by_contra hmiss
    apply h.obstruction (w := [2]) (y := [8,5,1]) (by norm_num) (by norm_num) le_rfl
      le_rfl (by norm_num) (by norm_num) _ _ (E := Iic a) isClosed_Iic _ N
    · intro k r hrN hr hkr hupper hd
      have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
      apply (div_le_iff₀ hr0).mpr
      apply le_of_not_gt
      intro hlt
      exact hmiss ⟨k,r,hrN,hlt,by exact_mod_cast (show k ≤ 3*r from hupper),hd⟩
    · simpa [Psi,add_assoc] using ProbExample.head_eq one_pos le_rfl
    · intro k r hr hkr hupper hd
      refine three_strict k r hr hkr (lt_of_le_of_ne hupper ?_)
      intro he
      exact htop ⟨r,hr,he ▸ hd⟩
    · intro t ht ht9 hm
      apply three_gap t _ ht9
      by_contra! ht1
      have he := slope_small (y := [8,5,1]) ht (by
        simp only [forall_mem_cons,not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
        exact ⟨by linarith,by linarith,ht1⟩)
      change modalSlope [8,5,1] t ≤ a at hm
      rw [he] at hm
      norm_num at hm
      exact ha3.not_ge hm
  · rintro ⟨hl,hlim|⟨r,hr,hd⟩⟩
    · apply determines_equal_of_tests hl hlim
      intro a b ha hab hb
      norm_num at hb
      linarith
    intro x y hx3 hy3 hx hy hs ht
    refine (L_small_same_sum hx hy hx3 hy3 hs).mpr ⟨?_,?_⟩
    · obtain ⟨h0,hxu⟩ := (Triple.top_iff (x := x)).mp (le_refl _)
      refine Triple.top_iff.mpr ⟨h0,fun d hd => ?_⟩
      rcases (hy d hd).eq_or_lt with he|hp
      · exact he.symm.le.trans h0
      obtain ⟨u,hu,hdu⟩ := hl.max hx hy hs ht d hd hp
      exact hdu.trans (hxu u hu)
    · exact top_test_prod hr hx hy hx3 hy3 (ht _ _ (by omega) hr hd)

theorem probability_sampling_zero (D : ℕ → ℕ → Prop) : DeterminesProbability 0 D :=
  determines_probability_iff.mpr (equal_sampling_zero D)

theorem probability_sampling_one (D : ℕ → ℕ → Prop) : DeterminesProbability 1 D :=
  determines_probability_iff.mpr (equal_sampling_one D)

theorem probability_sampling_two (D : ℕ → ℕ → Prop) :
    DeterminesProbability 2 D ↔ ∃ k r : ℕ, r < k ∧ k ≤ 2*r ∧ D k r :=
  determines_probability_iff.trans (equal_sampling_two D)

theorem probability_sampling_three (D : ℕ → ℕ → Prop) :
    DeterminesProbability 3 D ↔ LowSamples D ∧ (LimitAt 3 D ∨ ∃ r : ℕ, 1 ≤ r ∧ D (3*r) r) :=
  determines_probability_iff.trans (equal_sampling_three D)

end KL
#print axioms KL.probability_sampling_zero
#print axioms KL.probability_sampling_one
#print axioms KL.probability_sampling_two
#print axioms KL.probability_sampling_three
end

/- ======== 61   KLRational ======== -/

/-!
# An executable exact comparison of the Klemeš orders

All inputs and all computations use rationals. The proof transports the
finite real criterion term by term. The examples are decided in the Lean
kernel and also interpreted as statements about the original real orders.
-/

namespace KL.Rational
open List

def count (x : List ℚ) (a : ℚ) : ℕ :=
  (x.filter (fun u => decide (a < u))).length

def low (x : List ℚ) (a : ℚ) : ℚ :=
  (x.filter (fun u => decide (u ≤ a))).sum

def high (x : List ℚ) (a : ℚ) : ℚ :=
  (x.filter (fun u => decide (a < u))).prod

def d (x y : List ℚ) (a : ℚ) : ℚ := (count x a : ℚ) - count y a
def D (x y : List ℚ) (a : ℚ) : ℚ := low y a - low x a
def P (x y : List ℚ) (a : ℚ) : ℚ := high x a / high y a
def candidate (x y : List ℚ) (a : ℚ) : ℚ := D x y a / d x y a

def start (x y : List ℚ) : Bool :=
  decide (count x 0 < count y 0 ∨ (count x 0 = count y 0 ∧ P x y 0 ≤ 1))

/-- Test one interval. The quotient in candidate is needed only when d > 0. -/
def testAt (x y : List ℚ) (a : ℚ) : Bool :=
  decide (0 < d x y a → a < candidate x y a →
    (∀ u ∈ x ++ y, a < u → candidate x y a ≤ u) →
    P x y a ≤ (candidate x y a) ^ (count x a - count y a))

/-- A decision procedure for nonnegative rational lists of any lengths. -/
def check (x y : List ℚ) : Bool :=
  decide (x.sum ≤ y.sum) && start x y && (0 :: (x++y)).all (testAt x y)

/-- A checked entry point. Return none if either input has a negative coordinate. -/
def guarded (x y : List ℚ) : Option Bool :=
  if ∀ u ∈ x ++ y, 0 ≤ u then some (check x y) else none

noncomputable section

def embed (x : List ℚ) : List ℝ := x.map (fun q : ℚ => (q:ℝ))

lemma cast_sum (x : List ℚ) : (embed x).sum = (x.sum:ℝ) := by
  simp [embed]

lemma cast_count (x : List ℚ) (a : ℚ) :
    Cell.count (embed x) (a:ℝ) = count x a := by
  induction x with
  | nil => simp [embed, Cell.count, count]
  | cons u x ih =>
    by_cases h : a < u
    · simpa [embed, Cell.count, count, h] using ih
    · simpa [embed, Cell.count, count, h] using ih

lemma cast_low (x : List ℚ) (a : ℚ) :
    Cell.low (embed x) (a:ℝ) = (low x a:ℝ) := by
  induction x with
  | nil => simp [embed, Cell.low, low]
  | cons u x ih =>
    by_cases h : u ≤ a
    · simpa [embed, Cell.low, low, h] using
        congrArg (fun z : ℝ => (u:ℝ)+z) ih
    · simpa [embed, Cell.low, low, h] using ih

lemma cast_high (x : List ℚ) (a : ℚ) :
    Cell.high (embed x) (a:ℝ) = (high x a:ℝ) := by
  induction x with
  | nil => simp [embed, Cell.high, high]
  | cons u x ih =>
    by_cases h : a < u
    · simpa [embed, Cell.high, high, h] using
        congrArg (fun z : ℝ => (u:ℝ)*z) ih
    · simpa [embed, Cell.high, high, h] using ih

lemma cast_d (x y : List ℚ) (a : ℚ) :
    Cell.d (embed x) (embed y) (a:ℝ) = (d x y a:ℝ) := by
  simp [Cell.d, d, cast_count]

lemma cast_D (x y : List ℚ) (a : ℚ) :
    Cell.D (embed x) (embed y) (a:ℝ) = (D x y a:ℝ) := by
  simp [Cell.D, D, cast_low]

lemma cast_P (x y : List ℚ) (a : ℚ) :
    Cell.P (embed x) (embed y) (a:ℝ) = (P x y a:ℝ) := by
  simp [Cell.P, P, cast_high]

lemma cast_candidate (x y : List ℚ) (a : ℚ) :
    Cell.candidate (embed x) (embed y) (a:ℝ) = (candidate x y a:ℝ) := by
  simp [Cell.candidate, candidate, cast_d, cast_D]

lemma cast_gap (x y : List ℚ) (a b : ℚ) :
    Cell.Gap (embed x) (embed y) (a:ℝ) (b:ℝ) ↔
    ∀ u ∈ x ++ y, a < u → b ≤ u := by
  unfold Cell.Gap embed
  rw [← map_append, List.forall_mem_map]
  simp only [Rat.cast_lt, Rat.cast_le]

lemma cast_start (x y : List ℚ) :
    Cell.start (embed x) (embed y) ↔ start x y = true := by
  have hx := cast_count x 0
  have hy := cast_count y 0
  have hp := cast_P x y 0
  rw [Rat.cast_zero] at hx hy hp
  rw [Cell.start, hx, hy, hp, start, decide_eq_true_iff]
  norm_cast

lemma cast_testAt (x y : List ℚ) (a : ℚ) :
    Cell.testAt (embed x) (embed y) (a:ℝ) ↔ testAt x y a = true := by
  rw [Cell.testAt, cast_d, cast_candidate, cast_gap, cast_P, cast_count, cast_count,
      testAt, decide_eq_true_iff]
  norm_cast

lemma check_iff_finite (x y : List ℚ) :
    check x y = true ↔ Cell.FiniteTest (embed x) (embed y) := by
  have hl : Cell.cuts (embed x) (embed y) = embed (0 :: (x++y)) := by
    simp [Cell.cuts, embed]
  rw [Cell.FiniteTest, hl, cast_start, cast_sum, cast_sum, check]
  simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, Rat.cast_le, and_assoc]
  have he : (∀ a ∈ embed (0 :: (x++y)), Cell.testAt (embed x) (embed y) a) ↔
      ∀ a ∈ 0 :: (x++y), testAt x y a = true := by
    rw [show embed (0 :: (x++y)) = List.map (fun u : ℚ => (u:ℝ)) (0 :: (x++y)) from rfl,
      List.forall_mem_map]
    simp only [cast_testAt]
  rw [he]

lemma nn_embed {x : List ℚ} (hx : ∀ u ∈ x, 0 ≤ u) : NN (embed x) := by
  intro u hu
  unfold embed at hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  exact_mod_cast hx v hv

/-- End-to-end correctness, with the real threshold definition on the right. -/
theorem check_iff_L {x y : List ℚ} (hx : ∀ u ∈ x, 0 ≤ u) (hy : ∀ u ∈ y, 0 ≤ u) :
    check x y = true ↔ L (embed x) (embed y) :=
  (check_iff_finite x y).trans (Cell.L_iff_test (nn_embed hx) (nn_embed hy)).symm

/-- The same Boolean computation decides all truncated exponential coefficients. -/
theorem check_iff_FOrder {x y : List ℚ} (hx : ∀ u ∈ x, 0 ≤ u) (hy : ∀ u ∈ y, 0 ≤ u) :
    check x y = true ↔ FOrder (embed x) (embed y) :=
  (check_iff_finite x y).trans (Cell.FOrder_iff_test (nn_embed hx) (nn_embed hy)).symm

theorem guarded_spec (x y : List ℚ) :
    guarded x y = some true ↔ (∀ u ∈ x ++ y, 0 ≤ u) ∧ L (embed x) (embed y) := by
  by_cases h : ∀ u ∈ x ++ y, 0 ≤ u
  · have hx : ∀ u ∈ x, 0 ≤ u := fun u hu => h u (mem_append.mpr (Or.inl hu))
    have hy : ∀ u ∈ y, 0 ≤ u := fun u hu => h u (mem_append.mpr (Or.inr hu))
    rw [guarded, if_pos h, Option.some.injEq, check_iff_L hx hy]
    exact ⟨fun hl => ⟨h, hl⟩, And.right⟩
  · rw [guarded, if_neg h]
    exact ⟨fun hh => by contradiction, fun hh => (h hh.1).elim⟩

section Examples
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem yes_example : check [15,2,2] [9,9,1] = true := by decide +kernel

theorem no_example : check [3,2,1/4] [6,3/4,49/100] = false := by decide +kernel


theorem zero_examples :
    check [0,0,0] [] = true ∧ check [] [0,0,0] = true ∧
    check [0,1] [1] = true ∧ check [1] [0,1] = true ∧
    check [1] [0,0] = false ∧ guarded [1,-1] [1] = none := by decide +kernel

/-- These triples have equal sums and equal products. One interior
threshold fails in the first direction. The reverse direction holds. -/
theorem same_sum_product :
    ([6,6,1] : List ℚ).sum = [9,2,2].sum ∧
    ([6,6,1] : List ℚ).prod = [9,2,2].prod ∧
    start [6,6,1] [9,2,2] = true ∧
    candidate [6,6,1] [9,2,2] 2 = 3 ∧
    testAt [6,6,1] [9,2,2] 2 = false ∧
    check [6,6,1] [9,2,2] = false ∧
    check [9,2,2] [6,6,1] = true := by decide +kernel

theorem yes_real :
    L [15,2,2] [9,9,1] ∧ FOrder [15,2,2] [9,9,1] := by
  have hx : ∀ u ∈ ([15,2,2] : List ℚ), 0 ≤ u := by decide +kernel
  have hy : ∀ u ∈ ([9,9,1] : List ℚ), 0 ≤ u := by decide +kernel
  simpa [embed] using And.intro ((check_iff_L hx hy).mp yes_example)
    ((check_iff_FOrder hx hy).mp yes_example)

theorem no_real :
    ¬ L [3,2,1/4] [6,3/4,49/100] := by
  have hx : ∀ u ∈ ([3,2,1/4] : List ℚ), 0 ≤ u := by decide +kernel
  have hy : ∀ u ∈ ([6,3/4,49/100] : List ℚ), 0 ≤ u := by decide +kernel
  have hh := mt (check_iff_L hx hy).mpr (by simp only [no_example, Bool.false_eq_true, not_false_eq_true])
  simpa [embed] using hh

theorem same_sum_product_real :
    ¬ L [6,6,1] [9,2,2] ∧ ¬ FOrder [6,6,1] [9,2,2] ∧
    L [9,2,2] [6,6,1] ∧ FOrder [9,2,2] [6,6,1] := by
  have hx : ∀ u ∈ ([6,6,1] : List ℚ), 0 ≤ u := by decide +kernel
  have hy : ∀ u ∈ ([9,2,2] : List ℚ), 0 ≤ u := by decide +kernel
  obtain ⟨_,_,_,_,_,hno,hyes⟩ := same_sum_product
  have hn : ¬ check [6,6,1] [9,2,2] = true := by simp [hno]
  simpa [embed] using And.intro (mt (check_iff_L hx hy).mpr hn)
    (And.intro (mt (check_iff_FOrder hx hy).mpr hn)
      (And.intro ((check_iff_L hy hx).mp hyes) ((check_iff_FOrder hy hx).mp hyes)))

end Examples
end

#print axioms check_iff_L
#print axioms check_iff_FOrder
#print axioms yes_real
#print axioms no_real
#print axioms same_sum_product
#print axioms same_sum_product_real
#print axioms guarded_spec

end KL.Rational

/- ======== 62   KLDimension ======== -/

/-!
# No finite family of scores determines Klemeš's L-order

This answers the fixed-function interpretation of the finite comparison
question in §7 of arXiv:0806.2686. Tests that depend on both inputs jointly
are different. We work solely with strictly decreasing positive triples.

The triples form arbitrarily large standard examples of order dimension.
The cross-comparison reduces to one scalar inequality. A supporting-line
bound for the logarithm handles all lower thresholds at once.
-/

noncomputable section
namespace KL

set_option maxHeartbeats 1200000

/-- The interior of the nonnegative ordered cone in dimension three. -/
def StrictTriple (x : List ℝ) : Prop :=
  ∃ a b c : ℝ, x = [a,b,c] ∧ 0 < c ∧ c < b ∧ b < a

namespace Dimension

private lemma psi_max {u t : ℝ} (ht : 0 < t) :
    psi t u = t * (u / max u t + Real.log (max u t) - Real.log t) := by
  rcases le_or_gt u t with hu | hu
  · rw [max_eq_right hu, psi, if_pos hu, add_sub_cancel_right, mul_div_cancel₀ _ ht.ne']
  · rw [max_eq_left hu.le, psi_log ht hu.le, div_self (ht.trans hu).ne']

private lemma gap_formula {x y z X Y Z T t : ℝ} (hT : 0 < T)
    (hprod : x*y = X*T) (ht : 0 < t) (htx : t ≤ x) (hty : t ≤ y) (htX : t ≤ X) :
    Psi [x,y,z] t - Psi [X,Y,Z] t =
    t * (1 + z / max z t - Y / max Y t - Z / max Z t +
      Real.log (T * max z t / (max Y t * max Z t))) := by
  have hpz : 0 < max z t := ht.trans_le (le_max_right _ _)
  have hpY : 0 < max Y t := ht.trans_le (le_max_right _ _)
  have hpZ : 0 < max Z t := ht.trans_le (le_max_right _ _)
  have hlogs := congrArg Real.log hprod
  rw [Real.log_mul (ht.trans_le htx).ne' (ht.trans_le hty).ne',
    Real.log_mul (ht.trans_le htX).ne' hT.ne'] at hlogs
  simp only [Psi, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [psi_log ht htx, psi_log ht hty, psi_log ht htX, psi_max (u := z) ht,
    psi_max (u := Y) ht, psi_max (u := Z) ht,
    Real.log_div (mul_pos hT hpz).ne' (mul_pos hpY hpZ).ne',
    Real.log_mul hT.ne' hpz.ne', Real.log_mul hpY.ne' hpZ.ne']
  linarith only [congrArg (fun u : ℝ => t*u) hlogs]

/-- A lower-level contribution is increasing after truncation and
division by the truncated level. -/
private lemma max_ratio {z Z t : ℝ} (ht : 0 < t) (hz : 0 < z) (hzZ : z ≤ Z) :
    z * max Z t ≤ Z * max z t := by
  rcases le_or_gt Z t with h | h
  · rw [max_eq_right h, max_eq_right (hzZ.trans h)]
    exact mul_le_mul_of_nonneg_right hzZ ht.le
  · rw [max_eq_left h.le, mul_comm z]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hz.le.trans hzZ)

/-- Algebraic remainder of the logarithmic tangent bound.
Here u,v,w stand for max z t, max Y t and max Z t. -/
private lemma scalar_bound {z Y Z T u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hzY : z ≤ Y) (huv : u ≤ v) (huw : u ≤ w)
    (hr : z*w ≤ Z*u) (hD : T ≤ Y+Z-z) :
    T*u/(v*w) + z/u ≤ Y/v + Z/w := by
  have h1 := mul_nonneg (sub_nonneg.mpr huw) (mul_nonneg hu.le (sub_nonneg.mpr hzY))
  have h2 := mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hr)
  have h3 := mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg u)
  field_simp
  linarith only [h1, h2, h3]

private lemma lower_thresholds {x y z X Y Z T t : ℝ}
    (hz : 0 < z) (hzZ : z ≤ Z) (hzY : z ≤ Y) (hT : 0 < T)
    (hprod : x*y = X*T) (hD : T ≤ Y+Z-z)
    (ht : 0 < t) (htx : t ≤ x) (hty : t ≤ y) (htX : t ≤ X) :
    Psi [x,y,z] t ≤ Psi [X,Y,Z] t := by
  have hpz : 0 < max z t := ht.trans_le (le_max_right _ _)
  have hpY : 0 < max Y t := ht.trans_le (le_max_right _ _)
  have hpZ : 0 < max Z t := ht.trans_le (le_max_right _ _)
  apply sub_nonpos.mp
  rw [gap_formula hT hprod ht htx hty htX]
  apply mul_nonpos_of_nonneg_of_nonpos ht.le
  have hb := scalar_bound hpz hpY hpZ hzY (max_le_max hzY le_rfl)
    (max_le_max hzZ le_rfl) (max_ratio ht hz hzZ) hD
  have hl := Real.log_le_sub_one_of_pos (div_pos (mul_pos hT hpz) (mul_pos hpY hpZ))
  linarith only [hb, hl]

/-- For two interlaced triples, the sole obstruction is the threshold T. -/
theorem triple_iff {x y z X Y Z T : ℝ}
    (hz : 0 < z) (hzZ : z < Z) (hZY : Z < Y) (hYT : Y < T)
    (hTy : T < y) (hyx : y < x) (hxX : x < X) (hprod : x*y = X*T) :
    L [x,y,z] [X,Y,Z] ↔ T ≤ Y+Z-z := by
  have hzT := (hzZ.trans hZY).trans hYT
  have hT := hz.trans hzT
  have hyX := hyx.trans hxX
  constructor
  · intro h
    have hgap := gap_formula (z := z) (Y := Y) (Z := Z) hT hprod hT
      (hTy.trans hyx).le hTy.le (hTy.trans hyX).le
    rw [max_eq_right hzT.le, max_eq_right hYT.le, max_eq_right (hZY.trans hYT).le,
      div_self (mul_pos hT hT).ne', Real.log_one] at hgap
    have hf : T * (1 + z/T - Y/T - Z/T + 0) = T + z - Y - Z := by
      field_simp
      ring
    rw [hf] at hgap
    linarith only [hgap, h T hT]
  · intro hD
    have hs : ([x,y,z] : List ℝ).sum ≤ [X,Y,Z].sum := by
      have hx := mul_nonneg (sub_nonneg.mpr hxX.le) (sub_nonneg.mpr hyX.le)
      have hp := mul_le_mul_of_nonneg_left hD (hT.trans (hTy.trans hyX)).le
      simp only [List.sum_cons, List.sum_nil, add_zero]
      apply (mul_le_mul_iff_right₀ (hT.trans (hTy.trans hyX))).mp
      linarith only [hprod, hx, hp]
    apply barrier (M := X) (a := y)
    · simp only [nn_cons, nn_nil, and_true]
      exact ⟨(hT.trans (hTy.trans hyx)).le, (hT.trans hTy).le, hz.le⟩
    · simp only [nn_cons, nn_nil, and_true]
      exact ⟨(hT.trans (hTy.trans hyX)).le, (hz.trans (hzZ.trans hZY)).le, (hz.trans hzZ).le⟩
    · exact (hT.trans hTy).le
    · have hYX := hYT.trans (hTy.trans hyX)
      simp [hYX.le, (hZY.trans hYX).le]
    · exact hs
    · intro t ht hty
      exact lower_thresholds hz hzZ.le (hzZ.trans hZY).le hT hprod hD ht
        (hty.trans hyx.le) hty (hty.trans hyX.le)
    · apply at_most_one
      intro u hu _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact le_rfl
      · exact (hzT.trans hTy).le

def low (p : ℝ) : List ℝ := [3, 2+p, 1/4 - p/2 - p^2]

def high (q ε : ℝ) : List ℝ := [6/(1+4*q), 3/4, 1/2 + 4*q + q^2 - ε]

/-- In particular the sums have the correct strict order for every pair,
including the pairs for which the L-order fails. -/
theorem parameters {p q ε : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1/100)
    (hq0 : 0 ≤ q) (hq : q ≤ 1/100) (he0 : 0 ≤ ε) (he : ε ≤ 1/100) :
    StrictTriple (low p) ∧ StrictTriple (high q ε) ∧
    (low p).sum < (high q ε).sum ∧
    (L (low p) (high q ε) ↔ ε ≤ (p-q)^2) := by
  let z := 1/4 - p/2 - p^2
  let Z := 1/2 + 4*q + q^2 - ε
  let X := 6/(1+4*q)
  let T := (1+p/2)*(1+4*q)
  have hz : 0 < z := by
    unfold z
    linarith only [hp, mul_le_mul_of_nonneg_right hp hp0]
  have hz1 : z ≤ 1/4 := by unfold z; linarith only [hp0, sq_nonneg p]
  have hZ0 : 1/4 < Z := by unfold Z; linarith only [he, hq0, sq_nonneg q]
  have hzZ := hz1.trans_lt hZ0
  have hZY : Z < 3/4 := by
    unfold Z
    linarith only [he0, hq, mul_le_mul_of_nonneg_right hq hq0]
  have hYT : 3/4 < T := by unfold T; linarith only [hp0,hq0,mul_nonneg hp0 hq0]
  have hTy : T < 2+p := by
    unfold T
    linarith only [hp0,hq,mul_le_mul_of_nonneg_left hq hp0]
  have hyx : 2+p < 3 := by linarith
  have hden : 0 < 1+4*q := by linarith
  have hX : 11/2 < X := by
    unfold X
    exact (lt_div_iff₀ hden).mpr (by linarith)
  have hxX : 3 < X := by linarith
  have hprod : 3*(2+p) = X*T := by
    unfold X T
    field_simp
    ring
  refine ⟨⟨3, 2+p, z, rfl, hz, by linarith, hyx⟩,
    ⟨X, 3/4, Z, rfl, hz.trans hzZ, hZY, by linarith⟩, ?_, ?_⟩
  · change ([3, 2+p, z] : List ℝ).sum < [X, 3/4, Z].sum
    simp only [List.sum_cons, List.sum_nil, add_zero]
    linarith
  · apply (triple_iff hz hzZ hZY hYT hTy hyx hxX hprod).trans
    unfold T z Z
    constructor <;> intro h <;> linarith only [h]

/-- Standard examples of every finite size inside the strictly positive,
strictly decreasing cone. -/
theorem standard_family (k : ℕ) :
    ∃ x y : Fin k → List ℝ,
      (∀ i, StrictTriple (x i)) ∧ (∀ i, StrictTriple (y i)) ∧
      (∀ i j, (x i).sum < (y j).sum) ∧
      ∀ i j, L (x i) (y j) ↔ i ≠ j := by
  let δ : ℝ := 1/(100*((k:ℝ)+1))
  let ε := δ^2/2
  let p (i : Fin k) : ℝ := ((i.val:ℝ)+1)*δ
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/100 := by
    unfold δ
    apply (div_le_iff₀ (by positivity : 0 < 100*((k:ℝ)+1))).mpr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1/100 := by
    unfold ε
    linarith only [hd', mul_le_mul_of_nonneg_right hd' hd.le]
  have hp0 (i : Fin k) : 0 ≤ p i := by unfold p; positivity
  have hp (i : Fin k) : p i ≤ 1/100 := by
    unfold p δ
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 100*((k:ℝ)+1))).mpr
    have hi : (i.val:ℝ) ≤ (k:ℝ) := by exact_mod_cast (Nat.le_of_lt i.2)
    linarith only [hi]
  have sep (i j : Fin k) (hij : i < j) : ε ≤ (p i-p j)^2 := by
    have hstep : (i.val:ℝ) + 1 ≤ (j.val:ℝ) := by
      exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have hgap : δ ≤ p j - p i := by
      unfold p
      linarith only [mul_le_mul_of_nonneg_right hstep hd.le]
    have hsq := pow_le_pow_left₀ hd.le hgap 2
    unfold ε
    linarith only [hsq, sq_nonneg δ]
  have pairs (i j : Fin k) := parameters (hp0 i) (hp i) (hp0 j) (hp j) he.le he'
  refine ⟨fun i => low (p i), fun j => high (p j) ε, fun i => (pairs i i).1,
    fun i => (pairs i i).2.1, fun i j => (pairs i j).2.2.1, ?_⟩
  intro i j
  apply (pairs i j).2.2.2.trans
  constructor
  · intro h hij
    subst j
    rw [sub_self, zero_pow (by decide : 2 ≠ 0)] at h
    exact he.not_ge h
  · intro hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact sep i j h
    · rw [sub_sq_comm]
      exact sep j i h

end Dimension

/-- No collection of k fixed real-valued functions represents the L-order
by pointwise comparisons, even on strictly decreasing positive triples. -/
theorem no_finite_scores_strict (k : ℕ) (f : Fin k → List ℝ → ℝ) :
    ¬ (∀ x y, StrictTriple x → StrictTriple y →
        (L x y ↔ ∀ i, f i x ≤ f i y)) := by
  intro h
  obtain ⟨x,y,hx,hy,_,hcross⟩ := Dimension.standard_family (k+1)
  have diag (i : Fin (k+1)) : ∃ l : Fin k, f l (y i) < f l (x i) := by
    by_contra! hle
    exact (hcross i i).mp ((h _ _ (hx i) (hy i)).mpr hle) rfl
  let l (i : Fin (k+1)) := Classical.choose (diag i)
  have witness (i : Fin (k+1)) : f (l i) (y i) < f (l i) (x i) :=
    Classical.choose_spec (diag i)
  have inj : Function.Injective l := by
    intro i j hij
    by_contra hne
    have h1 := (h _ _ (hx i) (hy j)).mp ((hcross i j).mpr hne) (l j)
    have h2 := (h _ _ (hx j) (hy i)).mp ((hcross j i).mpr (Ne.symm hne)) (l j)
    have h3 := witness i
    rw [hij] at h3
    exact (lt_irrefl _) (h3.trans_le (h1.trans ((witness j).le.trans h2)))
  have hcard := Fintype.card_le_of_injective l inj
  simp only [Fintype.card_fin] at hcard
  omega

theorem no_finite_scores (k : ℕ) (f : Fin k → List ℝ → ℝ) :
    ¬ (∀ x y : List ℝ, x.length = 3 → y.length = 3 → NN x → NN y →
        (L x y ↔ ∀ i, f i x ≤ f i y)) := by
  intro h
  apply no_finite_scores_strict k f
  rintro _ _ ⟨a,b,c,rfl,hc,hb,ha⟩ ⟨A,B,C,rfl,hC,hB,hA⟩
  apply h _ _ rfl rfl
  · simp only [nn_cons, nn_nil, and_true]
    exact ⟨((hc.trans hb).trans ha).le, (hc.trans hb).le, hc.le⟩
  · simp only [nn_cons, nn_nil, and_true]
    exact ⟨((hC.trans hB).trans hA).le, (hC.trans hB).le, hC.le⟩


/-- Appending zeros leaves every threshold comparison unchanged and
takes the impossibility result to all dimensions n ≥ 3. -/
theorem no_finite_scores_of_three_le {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    (f : Fin k → List ℝ → ℝ) :
    ¬ (∀ x y : List ℝ, x.length = n → y.length = n → NN x → NN y →
        (L x y ↔ ∀ i, f i x ≤ f i y)) := by
  intro h
  let w := List.replicate (n-3) (0:ℝ)
  have hw : NN w := NN.repl le_rfl _
  have hlen (x : List ℝ) (hx : x.length = 3) : (x++w).length = n := by
    rw [List.length_append, hx, List.length_replicate]
    omega
  apply no_finite_scores k (fun i x => f i (x++w))
  intro x y hx hy hnx hny
  have hpad : L (x++w) (y++w) ↔ L x y := by
    simp only [L, psi_append, add_le_add_iff_right]
  exact hpad.symm.trans (h _ _ (hlen x hx) (hlen y hy) (nn_append.mpr ⟨hnx,hw⟩)
    (nn_append.mpr ⟨hny,hw⟩))

#print axioms Dimension.triple_iff
#print axioms Dimension.standard_family
#print axioms no_finite_scores_strict
#print axioms no_finite_scores
#print axioms no_finite_scores_of_three_le

end KL
end

/- ======== 63   KLProbDimension ======== -/

/-!
# No finite scores for positive probability four-vectors

The standard examples in KLDimension have unequal sums. To equalize
the sums we prepend a large coordinate to each triple. At small
thresholds this change can be absorbed into the first coordinate of the
lower triple. The remaining thresholds follow from the one-exception
bound. The estimates leave a quantitative gap on every cross-comparison.
-/

noncomputable section
namespace KL
open List

set_option maxHeartbeats 1400000

def StrictFour (x : List ℝ) : Prop :=
  ∃ A B C D : ℝ, x = [A,B,C,D] ∧ 0 < D ∧ D < C ∧ C < B ∧ B < A

namespace ProbDimension
open Dimension

private theorem lifted_iff {A B x y z X Y Z w T : ℝ}
    (hz : 0 < z) (hzZ : z < Z) (hZY : Z < Y) (hYT : Y < T)
    (hTy : T < y) (hyx : y < x) (hyw : y < w) (hwX : w < X)
    (hxB : x < B) (hXB : X < B) (hBA : B < A)
    (hchange : A*x = B*w) (hprod : w*y = X*T)
    (hs : A + (x + (y + z)) = B + (X + (Y + Z)))
    (hshort : w + (y + z) ≤ X + (Y + Z)) :
    L [A,x,y,z] [B,X,Y,Z] ↔ T ≤ Y+Z-z := by
  have hzY := hzZ.trans hZY
  have hYy := hYT.trans hTy
  have hzy := hzY.trans hYy
  have hv := hz.trans hzy
  have hx := hv.trans hyx
  have hw := hv.trans hyw
  have hX := hw.trans hwX
  have hB := hx.trans hxB
  have hA := hB.trans hBA
  have hyB := hyx.trans hxB
  have hYX := (hYy.trans hyw).trans hwX
  have hsmall (t : ℝ) (ht : 0 < t) (hty : t ≤ y) :
      Psi [A,x,y,z] t ≤ Psi [B,X,Y,Z] t ↔ Psi [w,y,z] t ≤ Psi [X,Y,Z] t := by
    have he := congrArg Real.log hchange
    rw [Real.log_mul hA.ne' hx.ne', Real.log_mul hB.ne' hw.ne'] at he
    have hpair : psi t A + psi t x = psi t B + psi t w := by
      rw [psi_log ht (hty.trans (hyB.trans hBA).le), psi_log ht (hty.trans hyx.le),
        psi_log ht (hty.trans hyB.le), psi_log ht (hty.trans hyw.le)]
      linarith only [congrArg (fun u : ℝ => t*u) he]
    simp only [psi_cons]
    constructor <;> intro h <;> linarith only [h, hpair]
  rw [← triple_iff hz hzZ hZY hYT hTy hyw hwX hprod]
  constructor
  · intro h
    apply barrier (M := X) (a := y)
    · exact nn_cons.mpr ⟨hw.le, nn_cons.mpr ⟨hv.le, nn_cons.mpr ⟨hz.le, nn_nil⟩⟩⟩
    · exact nn_cons.mpr ⟨hX.le, nn_cons.mpr ⟨(hz.trans hzY).le,
        nn_cons.mpr ⟨(hz.trans hzZ).le, nn_nil⟩⟩⟩
    · exact hv.le
    · simp [hYX.le, (hZY.trans hYX).le]
    · simpa only [List.sum_cons, List.sum_nil, add_zero] using hshort
    · exact fun t ht hty => (hsmall t ht hty).mp (h t ht)
    · apply at_most_one
      intro u hu _
      simp only [mem_cons, not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact le_rfl
      · exact hzy.le
  · intro h
    apply barrier (M := B) (a := y)
    · simp only [nn_cons, nn_nil, and_true]
      exact ⟨hA.le, hx.le, hv.le, hz.le⟩
    · simp only [nn_cons, nn_nil, and_true]
      exact ⟨hB.le, hX.le, (hz.trans hzY).le, (hz.trans hzZ).le⟩
    · exact hv.le
    · simp [hXB.le, (hYX.trans hXB).le, ((hZY.trans hYX).trans hXB).le]
    · simpa only [List.sum_cons, List.sum_nil, add_zero] using hs.le
    · exact fun t ht hty => (hsmall t ht hty).mpr (h t ht)
    · simp [hBA.not_gt, hyx, hxB, hzy.not_gt]

/-- Prefix a new maximum to bring the sum up to a common K. -/
def lift (K : ℝ) (x : List ℝ) : List ℝ := (K-x.sum) :: x

lemma lift_sum (K : ℝ) (x : List ℝ) : (lift K x).sum = K := by simp [lift]

/-- Keep a margin of at least ε before augmenting each cross-comparison. -/
theorem lift_parameters {p q ε : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1/100) (hq0 : 0 ≤ q) (hq : q ≤ 1/100)
    (he0 : 0 < ε) (he : ε ≤ 1/100) :
    let K := 100 / ε
    let x := lift K (low p)
    let y := lift K (high q ε)
    StrictFour x ∧ StrictFour y ∧
    (2*ε ≤ (p-q)^2 → L x y) ∧ (p = q → ¬ L x y) := by
  let z := 1/4 - p/2 - p^2
  let Z := 1/2 + 4*q + q^2 - ε
  let X := 6/(1+4*q)
  let T := (1+p/2)*(1+4*q)
  let K := 100 / ε
  let A := K - (low p).sum
  let B := K - (high q ε).sum
  let U := A / B
  have hz : 0 < z := by
    unfold z
    linarith only [hp, mul_le_mul_of_nonneg_right hp hp0]
  have hz1 : z ≤ 1/4 := by unfold z; linarith only [hp0, sq_nonneg p]
  have hZ0 : 1/4 < Z := by unfold Z; linarith only [he, hq0, sq_nonneg q]
  have hzZ := hz1.trans_lt hZ0
  have hZY : Z < 3/4 := by
    unfold Z
    linarith only [he0, hq, mul_le_mul_of_nonneg_right hq hq0]
  have hT : 1 ≤ T := by unfold T; linarith only [hp0, hq0, mul_nonneg hp0 hq0]
  have hT1 : T < 11/10 := by
    unfold T
    linarith only [hp, hq, mul_le_mul_of_nonneg_left hq hp0]
  have hden : 0 < 1+4*q := by linarith only [hq0]
  have hX : 11/2 < X := by
    unfold X
    exact (lt_div_iff₀ hden).mpr (by linarith only [hq])
  have hX1 : X ≤ 6 := by
    unfold X
    exact (div_le_iff₀ hden).mpr (by linarith only [hq0])
  have hA : A = K - (3 + ((2+p) + z)) := by simp [A, low, z]
  have hB : B = K - (X + (3/4 + Z)) := by simp [B, high, X, Z]
  have hK : 9000 < K := by
    unfold K
    exact (lt_div_iff₀ he0).mpr (by linarith only [he])
  have hBK : K - 8 < B := by linarith only [hB, hX1, hZY]
  have hBA : B < A := by linarith only [hA, hB, hX, hZ0, hp, hz1]
  have hB0 : 0 < B := by linarith only [hBK, hK]
  have hAB : A-B < 8 := by linarith only [hA, hBK, hz, hp0]
  have hU : 1 < U := (one_lt_div hB0).mpr hBA
  have hU1 : U < 1+ε/8 := by
    have hKe : ε*K = 100 := mul_div_cancel₀ _ he0.ne'
    have heB : 80 < ε*B := by
      linarith only [he, hKe, mul_lt_mul_of_pos_left hBK he0]
    exact (div_lt_iff₀ hB0).mpr (by linarith only [heB,hAB])
  have hU2 : U < 101/100 := by linarith only [he,hU1]
  have hTU : T < T*U := lt_mul_of_one_lt_right (by linarith only [hT]) hU
  have hTU1 : T*U < T+ε := by
    have hbound := mul_lt_mul_of_pos_left hU1 (by linarith only [hT] : 0 < T)
    linarith only [hbound, mul_lt_mul_of_pos_right hT1 he0, he0]
  have hsum : A + (3 + ((2+p)+z)) = B + (X + (3/4+Z)) := by
    linarith only [hA,hB]
  have hchange : A*3 = B*(3*U) := by
    unfold U
    field_simp
  have hprod : 3*U*(2+p) = X*(T*U) := by
    unfold X T
    field_simp
    ring
  have hcmp : L (lift K (low p)) (lift K (high q ε)) ↔ T*U ≤ 3/4+Z-z :=
    lifted_iff (A := A) (B := B) (x := 3) (y := 2+p) (X := X) (w := 3*U)
      (z := z) (Y := 3/4) (Z := Z) (T := T*U)
      hz hzZ hZY (by linarith only [hT,hTU])
      (by linarith only [hTU1,hT1,hp0,he]) (by linarith only [hp])
      (by linarith only [hU,hp]) (by linarith only [hU2,hX])
      (by linarith only [hBK,hK]) (by linarith only [hX1,hBK,hK])
      hBA hchange hprod hsum (by linarith only [hU2,hp,hz1,hX,hZ0])
  have hgap : 3/4+Z-z = T+(p-q)^2-ε := by unfold Z z T; ring
  refine ⟨⟨A,3,2+p,z,rfl,hz,by linarith only [hz1,hp0],by linarith only [hp],
    by linarith only [hBA,hBK,hK]⟩,
    ⟨B,X,3/4,Z,rfl,by linarith only [hZ0],hZY,by linarith only [hX],
      by linarith only [hX1,hBK,hK]⟩, ?_, ?_⟩
  · intro hsep
    exact hcmp.mpr (by linarith only [hgap,hsep,hTU1])
  · intro hdiag h
    have heq : (p-q)^2 = 0 := by rw [hdiag, sub_self]; ring
    have hbad := hcmp.mp h
    linarith only [hbad,hgap,hTU,heq,he0]

def scale (K : ℝ) (x : List ℝ) := x.map (fun u => u/K)

lemma scale_sum (x : List ℝ) (K : ℝ) : (scale K x).sum = x.sum/K := by
  induction x with
  | nil => simp [scale]
  | cons u x ih =>
    change u/K + (scale K x).sum = (u+x.sum)/K
    rw [ih, add_div]

private lemma scale_psi (u t : ℝ) {K : ℝ} (hK : 0 < K) :
    psi t (u/K) = psi (t*K) u / K := by
  rcases le_or_gt u (t*K) with hu | hu
  · rw [psi, if_pos ((div_le_iff₀ hK).mpr hu), psi, if_pos hu]
  · have he : u/K/t = u/(t*K) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    rw [psi, if_neg ((lt_div_iff₀ hK).mpr hu).not_ge, psi, if_neg hu.not_ge, he]
    field_simp

lemma scale_Psi (x : List ℝ) (t : ℝ) {K : ℝ} (hK : 0 < K) :
    Psi (scale K x) t = Psi x (t*K) / K := by
  induction x with
  | nil => simp [scale, Psi]
  | cons u x ih =>
    change psi t (u/K) + Psi (scale K x) t = (psi (t*K) u + Psi x (t*K))/K
    rw [scale_psi u t hK, ih, add_div]

theorem scale_L (x y : List ℝ) {K : ℝ} (hK : 0 < K) :
    L (scale K x) (scale K y) ↔ L x y := by
  constructor
  · intro h t ht
    have hh := h (t/K) (div_pos ht hK)
    rwa [scale_Psi x _ hK, scale_Psi y _ hK, div_mul_cancel₀ _ hK.ne',
      div_le_div_iff_of_pos_right hK] at hh
  · intro h t ht
    rw [scale_Psi x _ hK, scale_Psi y _ hK, div_le_div_iff_of_pos_right hK]
    exact h _ (mul_pos ht hK)

lemma scale_strict {x : List ℝ} {K : ℝ} (hK : 0 < K) (hx : StrictFour x) :
    StrictFour (scale K x) := by
  obtain ⟨A,B,C,D,rfl,hD,hC,hB,hA⟩ := hx
  exact ⟨A/K,B/K,C/K,D/K,rfl,div_pos hD hK,
    (div_lt_div_iff_of_pos_right hK).mpr hC,
    (div_lt_div_iff_of_pos_right hK).mpr hB,
    (div_lt_div_iff_of_pos_right hK).mpr hA⟩

theorem standard_probabilities (k : ℕ) :
    ∃ x y : Fin k → List ℝ,
      (∀ i, StrictFour (x i) ∧ (x i).sum = 1) ∧
      (∀ i, StrictFour (y i) ∧ (y i).sum = 1) ∧
      ∀ i j, L (x i) (y j) ↔ i ≠ j := by
  let δ : ℝ := 1/(100*((k:ℝ)+1))
  let ε := δ^2/2
  let K := 100/ε
  let p (i : Fin k) : ℝ := ((i.val:ℝ)+1)*δ
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/100 := by
    unfold δ
    apply (div_le_iff₀ (by positivity : 0 < 100*((k:ℝ)+1))).mpr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1/100 := by
    unfold ε
    linarith only [hd', mul_le_mul_of_nonneg_right hd' hd.le]
  have hK : 0 < K := by unfold K; positivity
  have hp0 (i : Fin k) : 0 ≤ p i := by unfold p; positivity
  have hp (i : Fin k) : p i ≤ 1/100 := by
    unfold p δ
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 100*((k:ℝ)+1))).mpr
    have hi : (i.val:ℝ) ≤ (k:ℝ) := by exact_mod_cast (Nat.le_of_lt i.2)
    linarith only [hi]
  have sep (i j : Fin k) (hij : i < j) : 2*ε ≤ (p i-p j)^2 := by
    have hstep : (i.val:ℝ) + 1 ≤ (j.val:ℝ) := by
      exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have hgap : δ ≤ p j - p i := by
      unfold p
      linarith only [mul_le_mul_of_nonneg_right hstep hd.le]
    have hsq := pow_le_pow_left₀ hd.le hgap 2
    unfold ε
    linarith only [hsq]
  have pairs (i j : Fin k) := lift_parameters (hp0 i) (hp i) (hp0 j) (hp j) he he'
  refine ⟨fun i => scale K (lift K (low (p i))), fun j => scale K (lift K (high (p j) ε)),
    fun i => ⟨scale_strict hK (pairs i i).1, ?_⟩,
    fun j => ⟨scale_strict hK (pairs j j).2.1, ?_⟩, ?_⟩
  · rw [scale_sum, lift_sum, div_self hK.ne']
  · rw [scale_sum, lift_sum, div_self hK.ne']
  · intro i j
    rw [scale_L _ _ hK]
    constructor
    · rintro h rfl
      exact (pairs i i).2.2.2 rfl h
    · intro hne
      apply (pairs i j).2.2.1
      rcases lt_or_gt_of_ne hne with h|h
      · exact sep i j h
      · rw [sub_sq_comm]
        exact sep j i h

end ProbDimension

/-- Strictly decreasing probability four-vectors contain standard
examples of arbitrarily large finite order dimension. -/
theorem no_finite_prob_scores_strict (k : ℕ) (f : Fin k → List ℝ → ℝ) :
    ¬ (∀ x y, StrictFour x → StrictFour y → x.sum = 1 → y.sum = 1 →
        (L x y ↔ ∀ i, f i x ≤ f i y)) := by
  intro h
  obtain ⟨x,y,hx,hy,hcross⟩ := ProbDimension.standard_probabilities (k+1)
  have cmp (i j : Fin (k+1)) :
      (∀ l, f l (x i) ≤ f l (y j)) ↔ i ≠ j :=
    (h _ _ (hx i).1 (hy j).1 (hx i).2 (hy j).2).symm.trans (hcross i j)
  have diag (i : Fin (k+1)) : ∃ l : Fin k, f l (y i) < f l (x i) := by
    by_contra! hle
    exact (cmp i i).mp hle rfl
  let l (i : Fin (k+1)) := Classical.choose (diag i)
  have witness (i : Fin (k+1)) : f (l i) (y i) < f (l i) (x i) :=
    Classical.choose_spec (diag i)
  have inj : Function.Injective l := by
    intro i j hij
    by_contra hne
    have h1 := (cmp i j).mpr hne (l j)
    have h2 := (cmp j i).mpr (Ne.symm hne) (l j)
    have h3 := witness i
    rw [hij] at h3
    exact (lt_irrefl _) (h3.trans_le (h1.trans ((witness j).le.trans h2)))
  have hcard := Fintype.card_le_of_injective l inj
  simp only [Fintype.card_fin] at hcard
  omega

/-- In all higher dimensions prepend identical positive coordinates and
renormalize, so even zero coordinates are unnecessary. -/
theorem no_finite_prob_scores_of_four_le {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
    (f : Fin k → List ℝ → ℝ) :
    ¬ (∀ x y : List ℝ, x.length = n → y.length = n →
        (∀ u ∈ x, 0 < u) → (∀ u ∈ y, 0 < u) → x.sum = 1 → y.sum = 1 →
        (L x y ↔ ∀ i, f i x ≤ f i y)) := by
  intro h
  let w := List.replicate (n-4) (1:ℝ)
  let K : ℝ := ((n-4:ℕ) : ℝ)+1
  let pad (x : List ℝ) := ProbDimension.scale K (w++x)
  have hp : 0 < K := by unfold K; positivity
  have valid (x : List ℝ) (hx : StrictFour x) (hs : x.sum = 1) :
      (pad x).length = n ∧ (∀ u ∈ pad x, 0 < u) ∧ (pad x).sum = 1 := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨A,B,C,D,rfl,_⟩ := hx
      simp only [pad, ProbDimension.scale, length_map, length_append, w,
        length_replicate, length_cons, length_nil]
      omega
    · intro u hu
      unfold pad ProbDimension.scale at hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      apply div_pos _ hp
      rcases mem_append.mp hv with hv|hv
      · obtain ⟨_,rfl⟩ := mem_replicate.mp hv
        exact zero_lt_one
      · obtain ⟨A,B,C,D,rfl,hD,hC,hB,hA⟩ := hx
        simp only [mem_cons, not_mem_nil, or_false] at hv
        rcases hv with rfl|rfl|rfl|rfl <;> linarith
    · unfold pad
      rw [ProbDimension.scale_sum, List.sum_append, hs]
      have hw : w.sum + 1 = K := by simp [w, K, nsmul_eq_mul]
      rw [hw, div_self hp.ne']
  apply no_finite_prob_scores_strict k (fun i x => f i (pad x))
  intro x y hx hy hs ht
  have hpad : L (pad x) (pad y) ↔ L x y := by
    unfold pad
    rw [ProbDimension.scale_L _ _ hp]
    simp only [L, psi_append, add_le_add_iff_left]
  obtain ⟨hxl,hxp,hxs⟩ := valid x hx hs
  obtain ⟨hyl,hyp,hys⟩ := valid y hy ht
  exact hpad.symm.trans (h _ _ hxl hyl hxp hyp hxs hys)

#print axioms ProbDimension.lift_parameters
#print axioms ProbDimension.standard_probabilities
#print axioms no_finite_prob_scores_strict
#print axioms no_finite_prob_scores_of_four_le

end KL
end

/- ======== 64   KLUniversalPos ======== -/

/-!
# Positive schedules for sparse tests

An involution on the natural numbers restricts to an involution on the
positive integers if it fixes zero. Replacing the orbit of zero by fixed
points changes at most two indices and preserves density in every tail.
-/

noncomputable section
namespace KL

/-- There is a single involution fixing zero whose selected slopes are
dense in every tail of the allowed cutoffs. -/
theorem positive_dense_schedule (S : ℕ → Prop) (hs : ∀ N : ℕ, ∃ r ≥ N, S r) :
    ∃ f : ℕ → ℕ, Function.Involutive f ∧ f 0 = 0 ∧
      DenseSlopes (fun k r => S r ∧ k = f r) := by
  obtain ⟨g,hi,hd⟩ := exists_involutive_schedule S hs
  let f := fun j : ℕ => if j = 0 ∨ j = g 0 then j else g j
  refine ⟨f,?_,by simp [f],?_⟩
  · intro j
    by_cases hj : j = 0 ∨ j = g 0
    · simp only [f, if_pos hj]
    · have hgj : ¬ (g j = 0 ∨ g j = g 0) := by
        rintro (h|h)
        · exact hj (Or.inr ((hi j).symm.trans (congrArg g h)))
        · exact hj (Or.inl (hi.injective h))
      simp only [f, if_neg hj, if_neg hgj, hi j]
  · intro a b ha hab R
    obtain ⟨k,r,hr,hka,hkb,hS,hk⟩ := hd a b ha hab (max R (g 0 + 1))
    have hr' : g 0 + 1 ≤ r := (le_max_right _ _).trans hr
    have hn : ¬ (r = 0 ∨ r = g 0) := by omega
    exact ⟨k,r,(le_max_left _ _).trans hr,hka,hkb,hS,by simpa only [f,if_neg hn] using hk⟩

/-- One positive degree per positive cutoff suffices simultaneously for
all finite lists and all infinite nonnegative sequences. -/
theorem positive_involutive_schedule (S : ℕ → Prop) (hs : ∀ N : ℕ, ∃ r ≥ N, S r) :
    ∃ f : ℕ → ℕ, Function.Involutive f ∧ f 0 = 0 ∧
      (∀ x y : List ℝ, NN x → NN y →
        (L x y ↔ ∀ r : ℕ, 1 ≤ r → S r → F (f r) r x ≤ F (f r) r y)) ∧
      (∀ x y : ℕ → ℝ, InfNN x → InfNN y →
        (InfL x y ↔ ∀ r : ℕ, 1 ≤ r → S r →
          ∀ z : ℝ, (∀ m, F (f r) r (pref y m) ≤ z) → ∀ n, F (f r) r (pref x n) ≤ z)) := by
  obtain ⟨f,hi,h0,hd⟩ := positive_dense_schedule S hs
  refine ⟨f,hi,h0,?_,?_⟩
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

#print axioms KL.positive_dense_schedule
#print axioms KL.positive_involutive_schedule
end

/- ======== 65   KLWindowNear ======== -/

/-!
# Exponential separation up to the modal slope

One exponential rate works on every closed subinterval of a left
neighborhood of the modal slope. Only the cutoff needs to increase
as the upper endpoint approaches the slope.
-/

noncomputable section
namespace KL
open Real

/-- One rate and one lower endpoint work for every upper endpoint
strictly below the modal slope. -/
theorem uniform_window_below {x : List ℝ} {t z : ℝ}
    (hx : NN x) (ht : 0 < t) (hz : 0 ≤ z) (hgap : z < Psi x t) :
    ∃ a ε : ℝ, 0 < a ∧ a < modalSlope x t ∧ 0 < ε ∧
      ∀ b : ℝ, a < b → b < modalSlope x t →
        ∃ R : ℕ, 1 ≤ R ∧ ∀ k r : ℕ, R ≤ r → a * r < (k:ℝ) → (k:ℝ) < b * r →
          ∀ y : List ℝ, NN y → Psi y t ≤ z → exp (ε*k) * F k r y < F k r x := by
  obtain ⟨z',hzz,hzx⟩ := exists_between hgap
  obtain ⟨c,hc,S,hS⟩ := separation_cross hx ht hzx (2*x.length) (modalCost_pos hx ht)
  have hp : ∃ u ∈ x, 0 < u := by
    by_contra! hn
    have he := List.sum_eq_zero (l := x) (fun u hu => le_antisymm (hn u hu) (hx u hu))
    exact (hz.trans_lt (hgap.trans_le (Psi_sumBound x ht))).ne' he
  obtain ⟨a,ha,haα,h⟩ := slope_bridge hx ht hp hz hzz
  obtain ⟨N,hN⟩ := h S
  refine ⟨a,c / ((x.length:ℝ)+1),ha,haα,by positivity,?_⟩
  intro b _ hb
  obtain ⟨R,hR⟩ := exists_nat_gt ((x.length:ℝ)/(modalSlope x t-b))
  refine ⟨max N (R+1),le_trans (Nat.succ_pos _) (le_max_right _ _),?_⟩
  intro k r hr hka hkb y hy hyt
  obtain ⟨hNr,hRr⟩ := max_le_iff.mp hr
  have hk : k ≤ modalDegree r x t := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_trans _ (modalDegree_bounds hx ht r).1
    have hu := (div_lt_iff₀ (sub_pos.mpr hb)).mp
      (hR.trans_le (Nat.cast_le.mpr (Nat.le_of_lt hRr)))
    linarith only [hkb,hu]
  obtain ⟨s,hs,hsp,hsr,hscale,hlo,hhi⟩ := hN k r hNr hka hk
  exact transfer_gap hx hy ht hc hsp hsr hlo hhi
    (hS s hs hsp r (hsp.trans hsr) y hy
      ((mul_le_mul_of_nonneg_left hyt (Nat.cast_nonneg _)).trans hscale))

/-- The entire window can lie strictly between a prescribed lower
threshold and the modal slope. -/
theorem uniform_window_near {x : List ℝ} {t z L : ℝ}
    (hx : NN x) (ht : 0 < t) (hz : 0 ≤ z) (hgap : z < Psi x t)
    (hL : L < modalSlope x t) :
    ∃ a b ε : ℝ, 0 < a ∧ L < a ∧ a < b ∧ b < modalSlope x t ∧ 0 < ε ∧
      ∃ R : ℕ, 1 ≤ R ∧ ∀ k r : ℕ, R ≤ r → a * r < (k:ℝ) → (k:ℝ) < b * r →
        ∀ y : List ℝ, NN y → Psi y t ≤ z → exp (ε*k) * F k r y < F k r x := by
  obtain ⟨c,ε,hc,hcα,hε,h⟩ := uniform_window_below hx ht hz hgap
  obtain ⟨a,ha,haα⟩ := exists_between (max_lt hcα hL)
  obtain ⟨hca,hLa⟩ := max_lt_iff.mp ha
  obtain ⟨b,hab,hbα⟩ := exists_between haα
  obtain ⟨R,hR,hsep⟩ := h b (hca.trans hab) hbα
  refine ⟨a,b,ε,hc.trans hca,hLa,hab,hbα,hε,R,hR,?_⟩
  intro k r hr hka hkb
  exact hsep k r hr ((mul_le_mul_of_nonneg_right hca.le (Nat.cast_nonneg _)).trans_lt hka) hkb

end KL

#print axioms KL.uniform_window_below
#print axioms KL.uniform_window_near
end
