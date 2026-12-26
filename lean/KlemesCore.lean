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
