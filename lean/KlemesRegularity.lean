/-
Sharp regularity of paths with affine rank. Lean 4.24.0 / Mathlib v4.24.0.
Self-contained project source. No project .olean files are imported.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Order.Zorn
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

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

/- ======== 02   KLLists ======== -/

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

/- ======== 03   KLSquareEstimates ======== -/

/-!
# Quadratic control of the four algebraic moves

For the fourth move, l and H are fixed across all subintervals of an
arc. The estimate remains valid at a collision of the upper entries.
-/

noncomputable section
namespace KL
open List

def sqRank (M : ℝ) (x : List ℝ) : ℝ := M*x.sum - sqSum x/4

lemma sqRank_append (M : ℝ) (x y : List ℝ) :
    sqRank M (x ++ y) = sqRank M x + sqRank M y := by
  simp only [sqRank,sqSum,map_append,sum_append]
  ring

lemma sqRank_perm {x y : List ℝ} (p : x ~ y) (M : ℝ) : sqRank M x = sqRank M y := by
  rw [sqRank,sqRank,p.sum_eq,sq_perm p]

theorem sq_first {c δ M : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hM : c+δ ≤ M) :
    δ^2 ≤ 2*(sqRank M [c+δ] - sqRank M [c]) := by
  simp only [sqRank,sqSum,map_cons,map_nil,sum_cons,sum_nil]
  linarith only [mul_le_mul_of_nonneg_right hM hδ,mul_nonneg hc hδ,sq_nonneg δ]

theorem sq_second (M : ℝ) {b c δ : ℝ} (hδ : 0 ≤ δ) (hbc : b+δ ≤ c-δ) :
    δ^2 ≤ 2*(sqRank M [b+δ,c-δ] - sqRank M [b,c]) := by
  simp only [sqRank,sqSum,map_cons,map_nil,sum_cons,sum_nil]
  linarith only [mul_le_mul_of_nonneg_right hbc hδ]

namespace SquareEstimates

private lemma consecutive (m : ℕ) : 0 ≤ (m:ℝ)*((m:ℝ)-1) := by
  cases m with
  | zero => simp
  | succ m =>
    have hm : 1 ≤ ((m+1 : ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hm)

/-- The second-order binomial inequality, cleared of denominators. -/
private lemma binomial {a d : ℝ} (hd : 0 < d) (hda : d ≤ a) (m : ℕ) :
    d^m * (d^2 + (m:ℝ)*d*(a-d) + (m:ℝ)*(m-1)*(a-d)^2/2) ≤ d^2 * a^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ht := mul_nonneg (mul_nonneg (pow_nonneg hd.le m) (consecutive m))
      (pow_nonneg (sub_nonneg.mpr hda) 3)
    have hmul := mul_le_mul_of_nonneg_right ih (hd.le.trans hda)
    rw [pow_succ,pow_succ a,Nat.cast_succ]
    linarith only [ht,hmul]

def cost (m : ℕ) (a b d : ℝ) :=
  (m:ℝ)*(a-d)*(b-d) + (m:ℝ)*(m-1)*(a-d)^2/2

lemma cost_lower {a b d : ℝ} (hda : d ≤ a) (hab : a ≤ b) (m : ℕ) :
    ((m:ℝ)*(a-d))^2 ≤ 2*cost m a b d := by
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have h₁ := mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hda)) (sub_nonneg.mpr hab)
  have h₂ := mul_nonneg hm (sq_nonneg (a-d))
  unfold cost
  linarith only [h₁,h₂]

lemma cost_upper {a d b k K : ℝ} {m : ℕ} (hd : 0 < d) (hda : d ≤ a)
    (hdb : d ≤ b) (hk : 0 ≤ k) (hp : K*d^m = k*b*a^m) :
    k*cost m a b d ≤ d*(K-k*b-k*m*(a-d)) := by
  have hb : 0 ≤ b := hd.le.trans hdb
  have h := mul_le_mul_of_nonneg_left (binomial hd hda m) (mul_nonneg hk hb)
  have h₁ : k*b*(d^2 + (m:ℝ)*d*(a-d) + (m:ℝ)*(m-1)*(a-d)^2/2) ≤ K*d^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hd m)
    calc
      _ = k*b*(d^m * (d^2 + (m:ℝ)*d*(a-d) + (m:ℝ)*(m-1)*(a-d)^2/2)) := by ring
      _ ≤ k*b*(d^2 * a^m) := h
      _ = d^2*(k*b*a^m) := by ring
      _ = _ := by rw [← hp]; ring
  have h₂ := mul_nonneg (mul_nonneg hk (sub_nonneg.mpr hdb))
    (mul_nonneg (consecutive m) (sq_nonneg (a-d)))
  apply le_of_mul_le_mul_left _ hd
  unfold cost
  linarith only [h₁,h₂]

end SquareEstimates

open SquareEstimates

theorem sq_third {a c d C M : ℝ} {m : ℕ}
    (hm : 0 < m) (hd : 0 < d) (hda : d ≤ a) (hac : a ≤ c) (hcC : c ≤ C)
    (hp : C*d^m = c*a^m) (hM : (C :: replicate m d).sum ≤ M) :
    (a-d)^2 ≤ 8*(sqRank M (C :: replicate m d) - sqRank M (c :: replicate m a)) ∧
    (C-c)^2 ≤ 8*(sqRank M (C :: replicate m d) - sqRank M (c :: replicate m a)) := by
  let Z := cost m a c d
  let E := C-c-(m:ℝ)*(a-d)
  let D := sqRank M (C :: replicate m d) - sqRank M (c :: replicate m a)
  have hmc : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hδ := sub_nonneg.mpr hda
  have hmδ : a-d ≤ (m:ℝ)*(a-d) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hmc hδ
  have hz : ((m:ℝ)*(a-d))^2 ≤ 2*Z := cost_lower hda hac m
  have hz₀ : 0 ≤ Z := by linarith only [hz,sq_nonneg ((m:ℝ)*(a-d))]
  have he : Z ≤ d*E := by
    have h := cost_upper (m := m) (K := C) hd hda (hda.trans hac) zero_le_one
      (by simpa using hp)
    simpa only [one_mul] using h
  have hE : 0 ≤ E := le_of_mul_le_mul_left (by rw [mul_zero]; exact hz₀.trans he) hd
  have hr : 4*D = (4*M-2*C+E)*E-2*Z := by
    simp only [D,E,Z,cost,sqRank,sqSum,map_cons,map_replicate,sum_cons,sum_replicate,nsmul_eq_mul]
    ring
  have hC := ((hd.trans_le hda).trans_le hac).trans_le hcC
  have hmd : d ≤ (m:ℝ)*d := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hmc hd.le
  simp only [sum_cons,sum_replicate,nsmul_eq_mul] at hM
  have hlin : 4*d ≤ 4*M-2*C := by linarith only [hmd,hM,hC]
  have hD : E^2+2*Z ≤ 4*D := by
    linarith only [mul_le_mul_of_nonneg_right hlin hE,he,hr]
  have hc : (C-c)^2 ≤ 8*D := by
    rw [show C-c = E+(m:ℝ)*(a-d) by unfold E; ring]
    linarith only [hD,hz,sq_nonneg (E-(m:ℝ)*(a-d))]
  have hcmp : a-d ≤ C-c := hmδ.trans (sub_nonneg.mp hE)
  exact ⟨(pow_le_pow_left₀ hδ hcmp 2).trans hc,hc⟩

theorem sq_fourth (M : ℝ) {a b c d B C l H : ℝ} {m : ℕ}
    (hm : 0 < m) (hd : 0 < d) (hda : d ≤ a) (hab : a ≤ b) (hbB : b ≤ B)
    (hBC : B ≤ C) (hCc : C ≤ c) (hs : B+C+(m:ℝ)*d = b+c+(m:ℝ)*a)
    (hp : B*C*d^m = b*c*a^m) (hal : a ≤ l) (hlH : l < H) (hHc : H ≤ c) :
    (a-d)^2 ≤ (16*H/(H-l))*(sqRank M (B :: C :: replicate m d) -
      sqRank M (b :: c :: replicate m a)) ∧
    (B-b)^2 ≤ (16*H/(H-l))*(sqRank M (B :: C :: replicate m d) -
      sqRank M (b :: c :: replicate m a)) ∧
    (c-C)^2 ≤ (16*H/(H-l))*(sqRank M (B :: C :: replicate m d) -
      sqRank M (b :: c :: replicate m a)) := by
  let Z := cost m a b d
  let T := (c-C)*(c-B)
  let D := sqRank M (B :: C :: replicate m d) - sqRank M (b :: c :: replicate m a)
  have hc : 0 < c := (hd.trans_le hda).trans_le (hab.trans (hbB.trans (hBC.trans hCc)))
  have hmc : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hδ := sub_nonneg.mpr hda
  have hmδ : a-d ≤ (m:ℝ)*(a-d) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hmc hδ
  have hz : ((m:ℝ)*(a-d))^2 ≤ 2*Z := cost_lower hda hab m
  have hz₀ : 0 ≤ Z := by linarith only [hz,sq_nonneg ((m:ℝ)*(a-d))]
  have hv : (c-C)^2 ≤ T := by
    unfold T
    linarith only [mul_nonneg (sub_nonneg.mpr hCc) (sub_nonneg.mpr hBC)]
  have ht₀ := (sq_nonneg _).trans hv
  have ht : c*Z ≤ d*T := by
    have he : T = B*C-c*b-c*m*(a-d) := by
      unfold T
      have g := congrArg (fun u : ℝ => c*u) hs
      dsimp only at g
      linarith only [g]
    rw [he]
    exact cost_upper (m := m) hd hda (hda.trans hab) hc.le
      (by rw [hp,mul_comm b c])
  have hdc := (hda.trans hal).trans (hlH.le.trans hHc)
  have hzt : Z ≤ T :=
    le_of_mul_le_mul_left (ht.trans (mul_le_mul_of_nonneg_right hdc ht₀)) hc
  have hcompare : H*Z ≤ l*T :=
    (mul_le_mul_of_nonneg_right hHc hz₀).trans
      (ht.trans (mul_le_mul_of_nonneg_right (hda.trans hal) ht₀))
  have hB : B = b+(c-C)+(m:ℝ)*(a-d) := by linarith only [hs]
  have hr : 4*D = 2*(T-Z) := by
    simp only [D,T,Z,cost,sqRank,sqSum,map_cons,map_replicate,sum_cons,sum_replicate,nsmul_eq_mul]
    rw [hB]
    ring
  have hD : 8*T ≤ (16*H/(H-l))*D := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sub_pos.mpr hlH)).mpr
    have hr' := congrArg (fun u : ℝ => H*u) hr
    dsimp only at hr'
    linarith only [hcompare,hr']
  have ha : (a-d)^2 ≤ 8*T := by
    linarith only [pow_le_pow_left₀ hδ hmδ 2,hz,hzt,ht₀]
  have hbb : (B-b)^2 ≤ 8*T := by
    rw [hB]
    linarith only [sq_nonneg (c-C-(m:ℝ)*(a-d)),hv,hz,hzt,ht₀]
  have hcc : (c-C)^2 ≤ 8*T := by linarith only [hv,ht₀]
  exact ⟨ha.trans hD,hbb.trans hD,hcc.trans hD⟩

end KL

#print axioms KL.sq_first
#print axioms KL.sq_second
#print axioms KL.sq_third
#print axioms KL.sq_fourth
end

/- ======== 04   KLSortMatch ======== -/

/-!
# Sorting preserves a uniform matching bound

If a ≥ b and the squared gap exceeds the bound, every entry at least a
must be matched with an entry strictly above b. This count comparison is
invariant under permutations. On descending lists it passes to the tails,
so no two entries at the same position can have such a gap.
-/

noncomputable section
namespace KL
open List

def Matched (r : ℝ) (x y : List ℝ) : Prop :=
  List.Forall₂ (fun a b : ℝ => (a-b)^2 ≤ r) x y

namespace Matched

variable {r s : ℝ} {x y z u v : List ℝ} {a b : ℝ}

theorem nil : Matched r [] [] := Forall₂.nil

theorem cons (h : (a-b)^2 ≤ r) (hs : Matched r x y) :
    Matched r (a :: x) (b :: y) := Forall₂.cons h hs

theorem replicate (h : (a-b)^2 ≤ r) (m : ℕ) :
    Matched r (List.replicate m a) (List.replicate m b) := by
  induction m with
  | zero => exact Matched.nil
  | succ m ih =>
    rw [replicate_succ, replicate_succ]
    exact Matched.cons h ih

theorem refl (hr : 0 ≤ r) (x : List ℝ) : Matched r x x :=
  forall₂_same.mpr (by intro a _; simpa using hr)

theorem length_eq (h : Matched r x y) : x.length = y.length :=
  Forall₂.length_eq h

theorem symm (h : Matched r x y) : Matched r y x := by
  unfold Matched at h
  induction h with
  | nil => exact Matched.nil
  | cons h _ ih => exact Matched.cons (by linarith only [h]) ih

theorem mono (h : Matched r x y) (h' : r ≤ s) : Matched s x y :=
  Forall₂.imp (fun _ _ h₀ => h₀.trans h') h

theorem append (h : Matched r x y) (g : Matched r u v) :
    Matched r (x ++ u) (y ++ v) := by
  unfold Matched at h
  induction h with
  | nil => exact g
  | cons h _ ih => exact Matched.cons h ih

theorem append_same (h : Matched r x y) (hr : 0 ≤ r) (w : List ℝ) :
    Matched r (x ++ w) (y ++ w) := h.append (Matched.refl hr w)

theorem triangle (h : Matched r x y) (g : Matched s y z) :
    Matched (2*(r+s)) x z := by
  apply forall₂_of_length_eq_of_get (h.length_eq.trans g.length_eq)
  intro i hx hz
  have hy : i < y.length := by rw [← h.length_eq]; exact hx
  have hxy := Forall₂.get h hx hy
  have hyz := Forall₂.get g hy hz
  linarith only [hxy, hyz,
    sq_nonneg (x.get ⟨i,hx⟩ - 2*y.get ⟨i,hy⟩ + z.get ⟨i,hz⟩)]

theorem ofFn {n : ℕ} {x y : Fin n → ℝ}
    (h : Matched r (List.ofFn x) (List.ofFn y)) (i : Fin n) :
    (x i - y i)^2 ≤ r := by
  have hx : i.val < (List.ofFn x).length := by simp
  have hy : i.val < (List.ofFn y).length := by simp
  simpa [List.get_ofFn] using Forall₂.get h hx hy

private lemma count_le (P Q : ℝ → Bool)
    (hPQ : ∀ a b, (a-b)^2 ≤ r → P a → Q b) (h : Matched r x y) :
    (x.filter P).length ≤ (y.filter Q).length := by
  unfold Matched at h
  induction h with
  | nil => exact le_rfl
  | cons hab _ ih =>
    rw [filter_cons, filter_cons]
    split
    · rename_i hp
      rw [if_pos (hPQ _ _ hab hp)]
      exact Nat.succ_le_succ ih
    · split
      · exact ih.trans (Nat.le_succ _)
      · exact ih

/-- The one-sided threshold count comparison. -/
private def Counts (r : ℝ) (x y : List ℝ) : Prop :=
  ∀ a ∈ x, ∀ b : ℝ, b ≤ a → r < (a-b)^2 →
    (x.filter (fun t => decide (a ≤ t))).length ≤
    (y.filter (fun t => decide (b < t))).length

private lemma counts_perm (h : Matched r x y) (hu : x ~ u) (hv : y ~ v) :
    Counts r u v := by
  intro a _ b hba hbad
  rw [← (hu.filter _).length_eq, ← (hv.filter _).length_eq]
  refine count_le _ _ ?_ h
  intro z w hzw hz
  apply decide_eq_true
  by_contra! hw
  have hgap : a-b ≤ z-w := sub_le_sub (of_decide_eq_true hz) hw
  exact hbad.not_ge ((pow_le_pow_left₀ (sub_nonneg.mpr hba) hgap 2).trans hzw)

private lemma counts_tail (h : Counts r (a :: u) (b :: v))
    (hs : (a :: u).Pairwise (· ≥ ·)) : Counts r u v := by
  intro z hz w hw hbad
  have hc := h z (mem_cons_of_mem _ hz) w hw hbad
  have hza : z ≤ a := (pairwise_cons.mp hs).1 z hz
  rw [filter_cons, if_pos (decide_eq_true hza), filter_cons, length_cons] at hc
  split at hc
  · exact Nat.le_of_succ_le_succ hc
  · exact (Nat.le_succ _).trans hc

private lemma counts_head (h : Counts r (a :: u) (b :: v))
    (ht : (b :: v).Pairwise (· ≥ ·)) (hba : b ≤ a) : (a-b)^2 ≤ r := by
  by_contra! hbad
  have hc := h a mem_cons_self b hba hbad
  have he : ((b :: v).filter (fun t => decide (b < t))) = [] := by
    apply filter_eq_nil_iff.mpr
    intro w hw hlt
    have hwb : w ≤ b := (forall_mem_cons.mpr ⟨le_rfl, (pairwise_cons.mp ht).1⟩ :
      ∀ t ∈ b :: v, t ≤ b) w hw
    exact (of_decide_eq_true hlt).not_ge hwb
  rw [he, filter_cons, if_pos (decide_eq_true (le_refl a)), length_cons, length_nil] at hc
  exact Nat.not_succ_le_zero _ hc

private lemma of_counts (hlen : u.length = v.length)
    (hs : u.Pairwise (· ≥ ·)) (ht : v.Pairwise (· ≥ ·))
    (h : Counts r u v) (g : Counts r v u) : Matched r u v := by
  induction u generalizing v with
  | nil =>
    have he : v = [] := length_eq_zero_iff.mp hlen.symm
    subst v
    exact Matched.nil
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      refine Matched.cons ?_ (ih (Nat.succ.inj hlen) (pairwise_cons.mp hs).2
        (pairwise_cons.mp ht).2 (counts_tail h hs) (counts_tail g ht))
      rcases le_total b a with hba|hab
      · exact counts_head h ht hba
      · rw [show (a-b)^2 = (b-a)^2 by ring]
        exact counts_head g hs hab

/-- Sorting two matched lists in descending order cannot enlarge the
maximum distance between corresponding entries. -/
theorem sorted (h : Matched r x y) (hu : x ~ u) (hv : y ~ v)
    (hs : u.Pairwise (· ≥ ·)) (ht : v.Pairwise (· ≥ ·)) : Matched r u v :=
  of_counts (hu.length_eq.symm.trans (h.length_eq.trans hv.length_eq)) hs ht
    (counts_perm h hu hv) (counts_perm h.symm hv hu)

end Matched
end KL

#print axioms KL.Matched.sorted
#print axioms KL.Matched.triangle
#print axioms KL.Matched.mono
#print axioms KL.Matched.append_same
#print axioms KL.Matched.ofFn
end

/- ======== 05   KLRichBasic ======== -/

/-!
# Four algebraic moves on finite lists

In contrast with the compact-extremum proof of the coefficient theorem,
the fourth move here includes the collision of the two upper entries.
-/

noncomputable section
namespace KL
open List Set
open scoped ContDiff

structure RichMoves (R : List ℝ → List ℝ → Prop) : Prop where
  refl : ∀ {x}, NN x → R x x
  trans : ∀ {x y z}, R x y → R y z → R x z
  perm : ∀ {x y z w}, R x y → x ~ z → y ~ w → R z w
  append : ∀ {x y w}, R x y → NN w → R (x ++ w) (y ++ w)
  first : ∀ {c δ : ℝ}, 0 ≤ c → 0 ≤ δ → R [c] [c+δ]
  second : ∀ {b c δ : ℝ}, 0 ≤ b → 0 ≤ δ → b+δ ≤ c-δ → R [b,c] [b+δ,c-δ]
  third : ∀ {a c d C : ℝ} {m : ℕ}, 0 < m → 0 < d → d < a → a ≤ c → c ≤ C →
    C*d^m = c*a^m → R (c :: replicate m a) (C :: replicate m d)
  fourth : ∀ {a b c d B C : ℝ} {m : ℕ},
    0 < m → 0 < d → d < a → a ≤ b → b < c → b ≤ B → B ≤ C → C ≤ c →
    B+C+(m:ℝ)*d = b+c+(m:ℝ)*a → B*C*d^m = b*c*a^m →
    R (b :: c :: replicate m a) (B :: C :: replicate m d)

def RootArc (a b c d B C : ℝ) (m : ℕ) : Prop :=
  ∃ f g h : ℝ → ℝ,
    ContDiffOn ℝ ∞ f (Icc 0 1) ∧ ContDiffOn ℝ ∞ g (Icc 0 1) ∧
    ContDiffOn ℝ ∞ h (Icc 0 1) ∧
    f 0 = a ∧ g 0 = b ∧ h 0 = c ∧ f 1 = d ∧ g 1 = B ∧ h 1 = C ∧
    AntitoneOn f (Icc 0 1) ∧ MonotoneOn g (Icc 0 1) ∧ AntitoneOn h (Icc 0 1) ∧
    ∀ t ∈ Icc (0:ℝ) 1, g t+h t+(m:ℝ)*f t = b+c+(m:ℝ)*a ∧
      g t*h t*(f t)^m = b*c*a^m

end KL
end

/- ======== 06   KLSmoothTrace ======== -/

/-!
# Smooth paths in the ordered chamber

The extensions outside the unit interval are constant. A sum of
two rescaled paths, minus their common endpoint, concatenates them.
-/

noncomputable section
namespace KL.Smooth
open List Set
open scoped ContDiff

def Path (x y : List ℝ) : Prop :=
  ∃ (n : ℕ) (γ : ℝ → Fin n → ℝ),
    ContDiff ℝ ∞ γ ∧
    (∀ t ≤ 0, γ t = γ 0) ∧ (∀ t ≥ 1, γ t = γ 1) ∧
    x ~ ofFn (γ 0) ∧ y ~ ofFn (γ 1) ∧
    (∀ t, Antitone (γ t) ∧ NN (ofFn (γ t))) ∧
    ∀ s t, s ≤ t → L (ofFn (γ s)) (ofFn (γ t))

variable {x y z w : List ℝ}

lemma Path.perm (h : Path x y) (p : x ~ z) (q : y ~ w) : Path z w := by
  obtain ⟨n, γ, hd, h₀, h₁, hx, hy, hs, hl⟩ := h
  exact ⟨n, γ, hd, h₀, h₁, p.symm.trans hx, q.symm.trans hy, hs, hl⟩

lemma unique {n : ℕ} {x y : Fin n → ℝ} (hx : Antitone x) (hy : Antitone y)
    (hp : ofFn x ~ ofFn y) : x = y := by
  apply ofFn_injective
  apply List.eq_of_perm_of_sorted (r := (· ≥ ·)) hp
  · exact pairwise_ofFn.mpr (fun _ _ hij => hx hij.le)
  · exact pairwise_ofFn.mpr (fun _ _ hij => hy hij.le)

lemma Path.trans (p : Path x y) (q : Path y z) : Path x z := by
  obtain ⟨n, γ, hd, h₀, h₁, hx, hy, hs, hl⟩ := p
  obtain ⟨m, η, kd, k₀, k₁, ky, kz, ks, kl⟩ := q
  have he : n = m := by simpa using (hy.symm.trans ky).length_eq
  subst m
  have heq : γ 1 = η 0 := unique (hs 1).1 (ks 0).1 (hy.symm.trans ky)
  let ζ (t : ℝ) := γ (2*t) + η (2*t-1) - γ 1
  have hleft {t : ℝ} (ht : 2*t ≤ 1) : ζ t = γ (2*t) := by
    dsimp [ζ]
    rw [k₀ _ (by linarith), ← heq, add_sub_cancel_right]
  have hright {t : ℝ} (ht : 1 ≤ 2*t) : ζ t = η (2*t-1) := by
    dsimp [ζ]
    rw [h₁ _ ht, add_comm, add_sub_cancel_right]
  have hz₀ : ζ 0 = γ 0 := by rw [hleft (by norm_num), mul_zero]
  have hz₁ : ζ 1 = η 1 := by rw [hright (by norm_num), show (2:ℝ)*1-1 = 1 by norm_num]
  refine ⟨n, ζ, ?_, ?_, ?_, hz₀.symm ▸ hx, hz₁.symm ▸ kz, ?_, ?_⟩
  · exact ((hd.comp (contDiff_const.mul contDiff_id)).add
      (kd.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const
  · intro t ht
    rw [hz₀, hleft (by linarith), h₀ _ (by linarith)]
  · intro t ht
    rw [hz₁, hright (by linarith), k₁ _ (by linarith)]
  · intro t
    rcases le_total (2*t) 1 with h|h
    · rw [hleft h]
      exact hs _
    · rw [hright h]
      exact ks _
  · intro s t hst
    by_cases ht : 2*t ≤ 1
    · rw [hleft (show 2*s ≤ 1 by linarith), hleft ht]
      exact hl _ _ (by linarith)
    by_cases hu : 1 ≤ 2*s
    · rw [hright hu, hright (show 1 ≤ 2*t by linarith)]
      exact kl _ _ (by linarith)
    rw [hleft (not_le.mp hu).le, hright (not_le.mp ht).le]
    intro u hu'
    exact (hl _ 1 (not_le.mp hu).le u hu').trans (by
      rw [heq]
      exact kl 0 _ (by linarith) u hu')

def Stable (x y : List ℝ) : Prop := ∀ w : List ℝ, NN w → Path (x ++ w) (y ++ w)

lemma Stable.trans (p : Stable x y) (q : Stable y z) : Stable x z :=
  fun w hw => (p w hw).trans (q w hw)

lemma Stable.perm (h : Stable x y) (p : x ~ z) (q : y ~ w) : Stable z w :=
  fun a ha => (h a ha).perm (p.append_right _) (q.append_right _)

lemma Stable.append (h : Stable x y) (hw : NN w) : Stable (x ++ w) (y ++ w) := by
  intro v hv
  rw [append_assoc, append_assoc]
  exact h _ (nn_append.mpr ⟨hw,hv⟩)

end KL.Smooth

#print axioms KL.Smooth.Path.trans
end

/- ======== 07   KLSmoothSort ======== -/

/-!
# Sorting smooth arcs on intervals of fixed relative order
-/

noncomputable section
namespace KL.Smooth
open List Set
open scoped ContDiff

abbrev Curve := ℝ → ℝ
abbrev unitTime := Icc (0:ℝ) 1

def values (l : List Curve) (t : ℝ) := l.map (fun f => f t)

def Comparable (f g : Curve) (a b : ℝ) : Prop :=
  (∀ t ∈ Icc a b, f t ≤ g t) ∨ (∀ t ∈ Icc a b, g t ≤ f t)

structure Arc (l : List Curve) : Prop where
  smooth : ∀ f ∈ l, ContDiffOn ℝ ∞ f unitTime
  nn : ∀ t ∈ unitTime, NN (values l t)
  order : ∀ s ∈ unitTime, ∀ t ∈ unitTime, s ≤ t → L (values l s) (values l t)

lemma sorted_in_time {l : List Curve} {a b : ℝ}
    (hc : ∀ f ∈ l, ∀ g ∈ l, Comparable f g a b) :
    ∃ w : List Curve, w ~ l ∧ ∀ t ∈ Icc a b, Antitone (fun i => w.get i t) := by
  classical
  let r (f g : Curve) : Prop := f ∈ l → g ∈ l ∧ ∀ t ∈ Icc a b, g t ≤ f t
  letI : IsTrans Curve r := ⟨by
    intro f g h hfg hgh hf
    exact ⟨(hgh (hfg hf).1).1, fun t ht =>
      ((hgh (hfg hf).1).2 t ht).trans ((hfg hf).2 t ht)⟩⟩
  letI : IsTotal Curve r := ⟨by
    intro f g
    by_cases hf : f ∈ l
    · by_cases hg : g ∈ l
      · rcases hc f hf g hg with h|h
        · exact Or.inr (fun _ => ⟨hf,h⟩)
        · exact Or.inl (fun _ => ⟨hg,h⟩)
      · exact Or.inr (fun h => (hg h).elim)
    · exact Or.inl (fun h => (hf h).elim)⟩
  let w := l.mergeSort (fun f g => decide (r f g))
  have hw : w ~ l := mergeSort_perm _ _
  have hs : w.Pairwise r := sorted_mergeSort' r l
  refine ⟨w, hw, ?_⟩
  intro t ht i j hij
  rcases hij.eq_or_lt with rfl|h
  · exact le_rfl
  have hs' : (ofFn w.get).Pairwise r := by rwa [ofFn_get]
  have hf : w.get i ∈ l := hw.mem_iff.mp (get_mem _ _)
  exact (pairwise_ofFn.mp hs' h hf).2 t ht

lemma clock {a b : ℝ} (hab : a ≤ b) :
    ∃ α : Curve, ContDiff ℝ ∞ α ∧ Monotone α ∧
      (∀ t, α t ∈ Icc a b) ∧ (∀ t ≤ 0, α t = a) ∧ (∀ t ≥ 1, α t = b) := by
  let α (t : ℝ) := a + (b-a) * Real.smoothTransition t
  have h : 0 ≤ b-a := sub_nonneg.mpr hab
  refine ⟨α, contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff),
    fun _ _ hst => add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone hst) h), ?_, ?_, ?_⟩
  · intro t
    exact ⟨le_add_of_nonneg_right (mul_nonneg h (Real.smoothTransition.nonneg t)), by
      dsimp [α]
      linarith only [mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) h]⟩
  · intro t ht
    simp [α, Real.smoothTransition.zero_of_nonpos ht]
  · intro t ht
    simp [α, Real.smoothTransition.one_of_one_le ht]

lemma Arc.segment {l : List Curve} (hl : Arc l) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hc : ∀ f ∈ l, ∀ g ∈ l, Comparable f g a b) :
    Path (values l a) (values l b) := by
  obtain ⟨w, hw, hs⟩ := sorted_in_time hc
  obtain ⟨α, hα, hmono, hmem, h₀, h₁⟩ := clock hab
  let γ (t : ℝ) (i : Fin w.length) := w.get i (α t)
  have hu (t : ℝ) : α t ∈ unitTime := ⟨ha.trans (hmem t).1, (hmem t).2.trans hb⟩
  have hp (t : ℝ) : values l (α t) ~ ofFn (γ t) := by
    have e : ofFn (γ t) = (ofFn w.get).map (fun f => f (α t)) := by rw [map_ofFn]; rfl
    rw [e, ofFn_get]
    exact hw.symm.map _
  refine ⟨w.length, γ, ?_, ?_, ?_, ?_, ?_, fun t =>
    ⟨hs _ (hmem t), (hl.nn _ (hu t)).perm (hp t)⟩, ?_⟩
  · apply contDiff_pi.mpr
    intro i
    exact (hl.smooth _ (hw.mem_iff.mp (get_mem _ i))).comp_contDiff hα hu
  · intro t ht
    funext i
    dsimp [γ]
    rw [h₀ _ ht, h₀ 0 le_rfl]
  · intro t ht
    funext i
    dsimp [γ]
    rw [h₁ _ ht, h₁ 1 le_rfl]
  · simpa only [h₀ 0 le_rfl] using hp 0
  · simpa only [h₁ 1 le_rfl] using hp 1
  · intro s t hst
    exact (hl.order _ (hu s) _ (hu t) (hmono hst)).perm (hp s) (hp t)

end KL.Smooth

#print axioms KL.Smooth.Arc.segment
end

/- ======== 08   KLSquareTravel ======== -/

/-!
# Gluing paths with a quadratic estimate

The data carried through a concatenation consist of the sorted lists
and the continuous rank. A square estimate recovers continuity in
every coordinate when the terminal path is converted to vectors.
-/

noncomputable section
namespace KL.Square
open List Set

variable {x y z w : List ℝ} {M K J : ℝ}

structure Step (M K : ℝ) (x y : List ℝ) : Prop where
  rel : L x y
  rank : sqRank M x ≤ sqRank M y
  dist : Matched (K * (sqRank M y - sqRank M x)) x y

lemma Step.perm (h : Step M K x y) (p : x ~ z) (q : y ~ w)
    (hz : z.Pairwise (· ≥ ·)) (hw : w.Pairwise (· ≥ ·)) : Step M K z w := by
  refine ⟨h.rel.perm p q,?_,?_⟩
  · rw [← sqRank_perm p, ← sqRank_perm q]
    exact h.rank
  · rw [← sqRank_perm p, ← sqRank_perm q]
    exact h.dist.sorted p q hz hw

lemma Step.append (h : Step M K x y) (hk : 0 ≤ K) (w : List ℝ) :
    Step M K (x ++ w) (y ++ w) := by
  constructor
  · intro t ht
    rw [psi_append, psi_append]
    exact add_le_add (h.rel _ ht) le_rfl
  · rw [sqRank_append, sqRank_append]
    exact add_le_add h.rank le_rfl
  · rw [sqRank_append, sqRank_append, add_sub_add_right_eq_sub]
    exact h.dist.append_same (mul_nonneg hk (sub_nonneg.mpr h.rank)) w

lemma Step.extend (h : Step M K x y) (hKJ : K ≤ J) : Step M J x y :=
  ⟨h.rel, h.rank, h.dist.mono (mul_le_mul_of_nonneg_right hKJ (sub_nonneg.mpr h.rank))⟩

lemma Step.trans (h : Step M K x y) (g : Step M K y z) : Step M (2*K) x z := by
  refine ⟨fun u hu => (h.rel u hu).trans (g.rel u hu), h.rank.trans g.rank, ?_⟩
  apply (h.dist.triangle g.dist).mono
  exact le_of_eq (by ring)

def Travel (M : ℝ) (x y : List ℝ) : Prop :=
  ∃ (K : ℝ) (p : ℝ → List ℝ), 0 ≤ K ∧ Continuous (fun t => sqRank M (p t)) ∧
    (∀ t ≤ 0, p t = p 0) ∧ (∀ t ≥ 1, p t = p 1) ∧ x ~ p 0 ∧ y ~ p 1 ∧
    (∀ t, (p t).Pairwise (· ≥ ·) ∧ NN (p t)) ∧
    ∀ s t, s ≤ t → Step M K (p s) (p t)

lemma Travel.perm (h : Travel M x y) (p : x ~ z) (q : y ~ w) : Travel M z w := by
  obtain ⟨K,f,hk,hc,h₀,h₁,hx,hy,hs,hl⟩ := h
  exact ⟨K,f,hk,hc,h₀,h₁,p.symm.trans hx,q.symm.trans hy,hs,hl⟩

lemma Travel.sum_le (h : Travel M x y) : x.sum ≤ y.sum := by
  obtain ⟨_,_,_,_,_,_,hx,hy,hs,hl⟩ := h
  rw [hx.sum_eq,hy.sum_eq]
  exact (hl 0 1 zero_le_one).rel.sum_le (hs 0).2 (hs 1).2

lemma Travel.trans (p : Travel M x y) (q : Travel M y z) : Travel M x z := by
  obtain ⟨K,f,hk,hc,h₀,h₁,hx,hy,hs,hl⟩ := p
  obtain ⟨J,g,hj,gc,g₀,g₁,gy,gz,gs,gl⟩ := q
  have he : f 1 = g 0 := List.eq_of_perm_of_sorted (r := (· ≥ ·))
    (hy.symm.trans gy) (hs 1).1 (gs 0).1
  let A := max K J
  have ha : 0 ≤ A := hk.trans (le_max_left _ _)
  have h₂ : A ≤ 2*A := by linarith
  let h (t : ℝ) := if 2*t ≤ 1 then f (2*t) else g (2*t-1)
  have left {t : ℝ} (ht : 2*t ≤ 1) : h t = f (2*t) := if_pos ht
  have right {t : ℝ} (ht : 1 ≤ 2*t) : h t = g (2*t-1) := by
    rcases ht.eq_or_lt with h'|h'
    · unfold h
      rw [← h', if_pos le_rfl, sub_self, he]
    exact if_neg h'.not_ge
  have hzero : h 0 = f 0 := by rw [left (by norm_num),mul_zero]
  have hone : h 1 = g 1 := by rw [right (by norm_num),show (2:ℝ)*1-1 = 1 by norm_num]
  refine ⟨2*A,h,by positivity,?_,?_,?_,hzero.symm ▸ hx,hone.symm ▸ gz,?_,?_⟩
  · have e : (fun t => sqRank M (h t)) =
        fun t => sqRank M (f (2*t)) + sqRank M (g (2*t-1)) - sqRank M (f 1) := by
      funext t
      rcases le_total (2*t) 1 with h'|h'
      · rw [left h', g₀ _ (by linarith), ← he, add_sub_cancel_right]
      · rw [right h', h₁ _ h', add_comm, add_sub_cancel_right]
    rw [e]
    exact ((hc.comp (continuous_const.mul continuous_id')).add
      (gc.comp ((continuous_const.mul continuous_id').sub continuous_const))).sub continuous_const
  · intro t ht
    rw [hzero,left (by linarith),h₀ _ (by linarith)]
  · intro t ht
    rw [hone,right (by linarith),g₁ _ (by linarith)]
  · intro t
    rcases le_total (2*t) 1 with h'|h'
    · rw [left h']
      exact hs _
    rw [right h']
    exact gs _
  · intro s t hst
    by_cases ht : 2*t ≤ 1
    · rw [left (show 2*s ≤ 1 by linarith),left ht]
      exact (hl _ _ (by linarith)).extend ((le_max_left K J).trans h₂)
    by_cases hu : 1 ≤ 2*s
    · rw [right hu,right (show 1 ≤ 2*t by linarith)]
      exact (gl _ _ (by linarith)).extend ((le_max_right K J).trans h₂)
    rw [left (not_le.mp hu).le,right (not_le.mp ht).le]
    apply ((hl _ 1 (not_le.mp hu).le).extend (le_max_left K J)).trans
    rw [he]
    exact (gl 0 _ (by linarith)).extend (le_max_right K J)

def Stable (M : ℝ) (x y : List ℝ) : Prop :=
  ∀ w : List ℝ, NN w → (y ++ w).sum ≤ M → Travel M (x ++ w) (y ++ w)

lemma Stable.trans (h : Stable M x y) (g : Stable M y z) : Stable M x z := by
  intro w hw hm
  have hg := g w hw hm
  exact (h w hw (hg.sum_le.trans hm)).trans hg

lemma Stable.perm (h : Stable M x y) (p : x ~ z) (q : y ~ w) : Stable M z w := by
  intro a ha hm
  rw [← (q.append_right a).sum_eq] at hm
  exact (h a ha hm).perm (p.append_right _) (q.append_right _)

lemma Stable.append (h : Stable M x y) (hw : NN w) : Stable M (x ++ w) (y ++ w) := by
  intro v hv hm
  rw [append_assoc] at hm
  rw [append_assoc, append_assoc]
  exact h _ (nn_append.mpr ⟨hw,hv⟩) hm

end KL.Square

#print axioms KL.Square.Travel.trans
end

/- ======== 09   KLBarrier ======== -/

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

/- ======== 10   KLGeometry ======== -/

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

/- ======== 11   KLArcL ======== -/

/-!
# Direct threshold comparisons for the four algebraic moves

In the product-preserving cases, subtract the common logarithmic term
from each side. The remaining summand is decreasing below the threshold
and constant above it. The one-exception barrier covers larger thresholds.
-/

noncomputable section
namespace KL
open List

theorem arcL₁ {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) : L [c] [c+δ] := by
  apply barrier (a := 0) (M := c+δ) (by simp [hc]) (by simp [add_nonneg hc hδ]) le_rfl
  · simp
  · simp [hδ]
  · intro t ht hle
    exact False.elim (ht.not_ge hle)
  · exact at_most_one c (by simp)

theorem arcL₂ {b c δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hbc : b+δ ≤ c-δ) :
    L [b,c] [b+δ,c-δ] := by
  have hb' := add_nonneg hb hδ
  have hc' := hb'.trans hbc
  have hc : 0 ≤ c := hc'.trans (sub_le_self _ hδ)
  apply barrier (a := 0) (M := c-δ) (by simp [hb,hc]) (by simp [hb',hc']) le_rfl
  · simp [hbc]
  · simp only [sum_cons, sum_nil]
    linarith
  · intro t ht hle
    exact False.elim (ht.not_ge hle)
  · exact at_most_one b (cut_large (sub_le_self _ hδ) (by simp))

namespace ArcCompare

/-- Subtracting the common log term leaves an antitone function. -/
lemma residual {t d a : ℝ} (ht : 0 < t) (hd : 0 < d) (hda : d ≤ a) :
    psi t a - t * Real.log a ≤ psi t d - t * Real.log d := by
  have step (u : ℝ) (hdu : d ≤ u) (hut : u ≤ t) :
      u - t * Real.log u ≤ d - t * Real.log d := by
    have hu := hd.trans_le hdu
    have hlog := Real.log_le_sub_one_of_pos (div_pos hd hu)
    rw [Real.log_div hd.ne' hu.ne'] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog hu.le
    rw [mul_sub u (d/u), mul_div_cancel₀ _ hu.ne'] at hm
    linarith only [hm, mul_nonneg (sub_nonneg.mpr hut)
      (sub_nonneg.mpr (Real.log_le_log hd hdu))]
  rcases le_or_gt t d with htd|hdt
  · rw [psi_log ht (htd.trans hda), psi_log ht htd]
    exact le_of_eq (by ring)
  rw [show psi t d = d from if_pos hdt.le]
  rcases le_or_gt a t with hat|hta
  · rw [show psi t a = a from if_pos hat]
    exact step _ hda hat
  rw [psi_log ht hta.le]
  linarith only [step t hdt.le le_rfl]

lemma repl_upper {a c : ℝ} (hac : a ≤ c) (m : ℕ) :
    ∀ u ∈ replicate m a, u ≤ c := by
  intro u hu
  obtain ⟨_,rfl⟩ := mem_replicate.mp hu
  exact hac

end ArcCompare

open ArcCompare

theorem arcL₃ {a c d C : ℝ} {m : ℕ}
    (hd : 0 < d) (hda : d ≤ a) (hac : a ≤ c) (hcC : c ≤ C)
    (hp : C*d^m = c*a^m) : L (c :: replicate m a) (C :: replicate m d) := by
  have ha := hd.trans_le hda
  have hc := ha.trans_le hac
  have hC := hc.trans_le hcC
  have hlog : Real.log C + m*Real.log d = Real.log c + m*Real.log a := by
    have he := congrArg Real.log hp
    rw [Real.log_mul hC.ne' (pow_pos hd _).ne', Real.log_mul hc.ne' (pow_pos ha _).ne',
      Real.log_pow, Real.log_pow] at he
    exact he
  have hsmall (t : ℝ) (ht : 0 < t) (htc : t ≤ c) :
      Psi (c :: replicate m a) t ≤ Psi (C :: replicate m d) t := by
    simp only [psi_cons, psi_repl, psi_log ht htc, psi_log ht (htc.trans hcC)]
    linarith only [mul_le_mul_of_nonneg_left (residual ht hd hda) (Nat.cast_nonneg (α := ℝ) m),
      congrArg (fun z : ℝ => t*z) hlog]
  have hbound : ∀ u ∈ c :: replicate m a, u ≤ c :=
    forall_mem_cons.mpr ⟨le_rfl, repl_upper hac m⟩
  refine barrier (a := c) (M := C) (nn_cons.mpr ⟨hc.le, NN.repl ha.le _⟩)
    (nn_cons.mpr ⟨hC.le, NN.repl hd.le _⟩) hc.le ?_ ?_ hsmall ?_
  · exact forall_mem_cons.mpr ⟨le_rfl, repl_upper ((hda.trans hac).trans hcC) m⟩
  · rw [← Psi_eq_sum hbound]
    exact (hsmall c hc le_rfl).trans (Psi_sumBound _ hc)
  · exact at_most_one c (fun u hu _ => repl_upper hac m u hu)

theorem arcL₄ {a b c d B C : ℝ} {m : ℕ}
    (hd : 0 < d) (hda : d ≤ a) (hab : a ≤ b) (hbB : b ≤ B)
    (hBC : B ≤ C) (hCc : C ≤ c) (hs : B+C+(m:ℝ)*d = b+c+(m:ℝ)*a)
    (hp : B*C*d^m = b*c*a^m) :
    L (b :: c :: replicate m a) (B :: C :: replicate m d) := by
  have ha := hd.trans_le hda
  have hb := ha.trans_le hab
  have hB := hb.trans_le hbB
  have hC := hB.trans_le hBC
  have hc := hC.trans_le hCc
  have hbC := hbB.trans hBC
  have hlog : Real.log B + Real.log C + m*Real.log d =
      Real.log b + Real.log c + m*Real.log a := by
    have he := congrArg Real.log hp
    rw [Real.log_mul (mul_pos hB hC).ne' (pow_pos hd _).ne',
      Real.log_mul (mul_pos hb hc).ne' (pow_pos ha _).ne',
      Real.log_mul hB.ne' hC.ne', Real.log_mul hb.ne' hc.ne',
      Real.log_pow, Real.log_pow] at he
    exact he
  apply barrier (a := b) (M := C)
    (nn_cons.mpr ⟨hb.le, nn_cons.mpr ⟨hc.le, NN.repl ha.le _⟩⟩)
    (nn_cons.mpr ⟨hB.le, nn_cons.mpr ⟨hC.le, NN.repl hd.le _⟩⟩) hb.le
  · exact forall_mem_cons.mpr ⟨hBC, forall_mem_cons.mpr
      ⟨le_rfl, repl_upper ((hda.trans hab).trans hbC) m⟩⟩
  · simp only [sum_cons, sum_replicate, nsmul_eq_mul]
    linarith only [hs]
  · intro t ht htb
    simp only [psi_cons, psi_repl, psi_log ht htb, psi_log ht (htb.trans (hbC.trans hCc)),
      psi_log ht (htb.trans hbB), psi_log ht (htb.trans hbC)]
    linarith only [mul_le_mul_of_nonneg_left (residual ht hd hda) (Nat.cast_nonneg (α := ℝ) m),
      congrArg (fun z : ℝ => t*z) hlog]
  · exact at_most_one b (cut_large hCc (fun u hu _ => repl_upper hab m u hu))

end KL

#print axioms KL.arcL₁
#print axioms KL.arcL₂
#print axioms KL.arcL₃
#print axioms KL.arcL₄
end

/- ======== 12   KLRootArcAlgebra ======== -/

/-!
# Algebra for the smooth fourth move

The divided difference of the power function will be used at both ends
of the interval. At the lower end it regularizes the discriminant.
At any intermediate point it compares the two roots at different times.
-/

noncomputable section
namespace KL.RootArcAux
open Set
open scoped ContDiff

/-- Polynomial extension of the divided difference of the m-th power. -/
def geom (u v : ℝ) : ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℝ) 0 (fun n s => v^n + u*s)

lemma geom_succ (u v : ℝ) (n : ℕ) : geom u v (n+1) = v^n + u * geom u v n := rfl

lemma power_diff (u v : ℝ) (m : ℕ) :
    v^m - u^m = (v-u) * geom u v m := by
  induction m with
  | zero => simp [geom]
  | succ n ih =>
    rw [pow_succ, pow_succ, geom_succ]
    linear_combination u * ih

lemma geom_lower {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (m : ℕ) :
    (m : ℝ) * u^m ≤ u * geom u v m := by
  induction m with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom_succ, pow_succ, Nat.cast_succ]
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le huv n) hu.le
    have h₂ := mul_le_mul_of_nonneg_left ih hu.le
    linarith only [h₁, h₂]

lemma geom_pos {u v : ℝ} {m : ℕ} (hm : 0 < m) (hu : 0 < u) (huv : u ≤ v) :
    0 < geom u v m := by
  have h₁ : 0 < (m : ℝ) * u^m := by positivity
  exact pos_of_mul_pos_right (h₁.trans_le (geom_lower hu huv m)) hu.le

lemma geom_smooth {f : ℝ → ℝ} {s : Set ℝ} (u : ℝ)
    (hf : ContDiffOn ℝ ∞ f s) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun t => geom u (f t) m) s := by
  induction m with
  | zero => exact contDiffOn_const
  | succ n ih => exact (hf.pow n).add (contDiffOn_const.mul ih)

/-- The smooth factor left over after dividing by the lower-end displacement. -/
def excess (m : ℕ) (d v w : ℝ) := (w * geom d v m - m * d^m) / v^m

lemma excess_pos {d v w : ℝ} {m : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hdv : d ≤ v) (hdw : d < w) : 0 < excess m d v w := by
  have hv := hd.trans_le hdv
  apply div_pos _ (pow_pos hv _)
  exact sub_pos.mpr ((geom_lower hd hdv m).trans_lt
    (mul_lt_mul_of_pos_right hdw (geom_pos hm hd hdv)))

lemma excess_smooth {d : ℝ} {f w : ℝ → ℝ} {s : Set ℝ}
    (hf : ContDiffOn ℝ ∞ f s) (hw : ContDiffOn ℝ ∞ w s)
    (hp : ∀ t ∈ s, 0 < f t) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun t => excess m d (f t) (w t)) s := by
  exact ((hw.mul (geom_smooth d hf m)).sub contDiffOn_const).div (hf.pow m)
    (fun t ht => (pow_pos (hp t ht) m).ne')

lemma excess_eq {d v w B : ℝ} {m : ℕ} (hv : 0 < v) (hw : w = B - m * (v-d)) :
    (w - (v-d) * excess m d v w) * v^m = B * d^m := by
  unfold excess
  rw [sub_mul, mul_assoc (v-d), div_mul_cancel₀ _ (pow_pos hv m).ne']
  linear_combination w * power_diff d v m + d^m * hw

lemma ordered_pair {g h b c : ℝ} (hgh : g ≤ h) (hbc : b ≤ c)
    (hs : g+h = b+c) (hp : g*h = b*c) : g = b ∧ h = c := by
  have hs' : (g+h)^2 = (b+c)^2 := congrArg (fun z : ℝ => z^2) hs
  have hd : h-g = c-b := by
    apply (sq_eq_sq₀ (sub_nonneg.mpr hgh) (sub_nonneg.mpr hbc)).mp
    linear_combination hs' - 4 * hp
  constructor <;> linarith only [hs, hd]

/-- As the repeated value decreases from v to u, the two roots move inward.
The bound on their sum selects the correct side of the quadratic. -/
lemma move_inward {m : ℕ} {u v g h G H : ℝ} (hm : 0 < m) (hu : 0 < u)
    (huv : u ≤ v) (hug : u ≤ g) (hh : 0 ≤ h) (hleft : G + H ≤ 2*h)
    (hs : G+H+(m:ℝ)*u = g+h+(m:ℝ)*v) (hp : G*H*u^m = g*h*v^m) :
    g ≤ G ∧ H ≤ h := by
  have h₁ : (m:ℝ) * u^m ≤ g * geom u v m :=
    (geom_lower hu huv m).trans
      (mul_le_mul_of_nonneg_right hug (geom_pos hm hu huv).le)
  have h₂ : (g + m * (v-u)) * u^m ≤ g * v^m := by
    have h₃ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr huv)
    have h₄ := power_diff u v m
    linear_combination h₃ - g * h₄
  have hprod : (g + m * (v-u)) * h ≤ G*H := by
    apply (mul_le_mul_iff_left₀ (pow_pos hu m)).mp
    rw [hp]
    linarith only [mul_le_mul_of_nonneg_right h₂ hh]
  have hnonneg : 0 ≤ (G-h)*(H-h) := by
    linear_combination hprod + h * hs
  have hH : H ≤ h := by
    by_contra! hbad
    have hG : G < h := by linarith only [hleft, hbad]
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr hG) (sub_pos.mpr hbad)).not_ge hnonneg
  have hmuv := mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg (α := ℝ) m)
  exact ⟨by linarith only [hmuv, hs, hH], hH⟩

end KL.RootArcAux
end

/- ======== 13   KLRootArc ======== -/

/-!
# Smooth interpolation of the fourth algebraic move

The repeated value follows a quadratic clock. If the final two large
values coincide, this clock turns a square-root singularity into a
smooth linear factor that is nonnegative on the closed time interval.
-/

noncomputable section
namespace KL
open Set
open scoped ContDiff

namespace RootArcAux

lemma smooth_gap {a d B C m : ℝ} {f w K : ℝ → ℝ}
    (hda : d < a) (hc : 0 < C) (hBC : B ≤ C)
    (hf : ContDiffOn ℝ ∞ f (Icc 0 1)) (hw : ContDiffOn ℝ ∞ w (Icc 0 1))
    (hK : ContDiffOn ℝ ∞ K (Icc 0 1))
    (hf_def : ∀ t, f t = d + (a-d) * (1-t)^2)
    (hw_def : ∀ t, w t = B - m * (f t - d))
    (hfd : ∀ t ∈ Icc (0:ℝ) 1, d ≤ f t)
    (hwb : ∀ t ∈ Icc (0:ℝ) 1, w t ≤ B)
    (hKp : ∀ t ∈ Icc (0:ℝ) 1, 0 < K t) :
    ∃ r : ℝ → ℝ, ContDiffOn ℝ ∞ r (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ r t ∧
        r t ^ 2 = (C - w t)^2 + 4*C*(f t - d)*K t := by
  rcases hBC.eq_or_lt with h | h
  · let q (t : ℝ) := (a-d) * (m^2 * (f t-d) + 4*C*K t)
    have hq : ContDiffOn ℝ ∞ q (Icc 0 1) :=
      contDiffOn_const.mul
        ((contDiffOn_const.mul (hf.sub contDiffOn_const)).add (contDiffOn_const.mul hK))
    have hqpos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < q t :=
      mul_pos (sub_pos.mpr hda)
        (add_pos_of_nonneg_of_pos
          (mul_nonneg (sq_nonneg m) (sub_nonneg.mpr (hfd t ht)))
          (mul_pos (mul_pos (by norm_num) hc) (hKp t ht)))
    refine ⟨fun t => (1-t) * Real.sqrt (q t), ?_, ?_⟩
    · exact (contDiffOn_const.sub contDiffOn_id).mul
        (hq.sqrt fun t ht => (hqpos t ht).ne')
    · intro t ht
      refine ⟨mul_nonneg (sub_nonneg.mpr ht.2) (Real.sqrt_nonneg _), ?_⟩
      rw [mul_pow, Real.sq_sqrt (hqpos t ht).le, hw_def t, h]
      dsimp [q]
      rw [hf_def t]
      ring
  · let q (t : ℝ) := (C - w t)^2 + 4*C*(f t - d)*K t
    have hq : ContDiffOn ℝ ∞ q (Icc 0 1) :=
      ((contDiffOn_const.sub hw).pow 2).add
        ((contDiffOn_const.mul (hf.sub contDiffOn_const)).mul hK)
    have hqpos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < q t :=
      add_pos_of_pos_of_nonneg (pow_pos (sub_pos.mpr ((hwb t ht).trans_lt h)) 2)
        (mul_nonneg (mul_nonneg (mul_pos (by norm_num) hc).le
          (sub_nonneg.mpr (hfd t ht))) (hKp t ht).le)
    exact ⟨fun t => Real.sqrt (q t), hq.sqrt (fun t ht => (hqpos t ht).ne'),
      fun t ht => ⟨Real.sqrt_nonneg _, Real.sq_sqrt (hqpos t ht).le⟩⟩

lemma smooth_roots {a d B C : ℝ} {m : ℕ} {f w : ℝ → ℝ}
    (hm : 0 < m) (hd : 0 < d) (hda : d < a) (hc : 0 < C) (hBC : B ≤ C)
    (hf : ContDiffOn ℝ ∞ f (Icc 0 1)) (hw : ContDiffOn ℝ ∞ w (Icc 0 1))
    (hf_def : ∀ t, f t = d + (a-d) * (1-t)^2)
    (hw_def : ∀ t, w t = B - m * (f t - d))
    (hfd : ∀ t ∈ Icc (0:ℝ) 1, d ≤ f t)
    (hwd : ∀ t ∈ Icc (0:ℝ) 1, d < w t)
    (hwb : ∀ t ∈ Icc (0:ℝ) 1, w t ≤ B) :
    ∃ g h : ℝ → ℝ, ContDiffOn ℝ ∞ g (Icc 0 1) ∧ ContDiffOn ℝ ∞ h (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, g t ≤ h t ∧ C ≤ h t ∧
        g t+h t = w t+C ∧ g t*h t*(f t)^m = B*C*d^m := by
  let K (t : ℝ) := excess m d (f t) (w t)
  have hK : ContDiffOn ℝ ∞ K (Icc 0 1) :=
    excess_smooth hf hw (fun t ht => hd.trans_le (hfd t ht)) m
  have hKp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < K t :=
    excess_pos hm hd (hfd t ht) (hwd t ht)
  obtain ⟨r, hr, hr'⟩ := smooth_gap hda hc hBC hf hw hK hf_def hw_def hfd hwb hKp
  let g (t : ℝ) := (w t + C - r t)/2
  let h (t : ℝ) := (w t + C + r t)/2
  refine ⟨g, h, ((hw.add contDiffOn_const).sub hr).div_const 2,
    ((hw.add contDiffOn_const).add hr).div_const 2, ?_⟩
  intro t ht
  obtain ⟨hrp, hrsq⟩ := hr' t ht
  have hgap : C - w t ≤ r t := by
    apply (sq_le_sq₀ (sub_nonneg.mpr ((hwb t ht).trans hBC)) hrp).mp
    rw [hrsq]
    exact le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (mul_pos (by norm_num) hc).le (sub_nonneg.mpr (hfd t ht))) (hKp t ht).le)
  refine ⟨by dsimp [g, h]; linarith only [hrp],
    by dsimp [h]; linarith only [hgap], by dsimp [g, h]; ring, ?_⟩
  have heq : g t*h t = C*(w t - (f t-d)*K t) := by
    dsimp [g, h]
    linear_combination -(1/4) * hrsq
  rw [heq, mul_assoc, show (w t - (f t - d) * K t) * (f t)^m = B * d^m from
    excess_eq (hd.trans_le (hfd t ht)) (hw_def t)]
  ring

end RootArcAux


open RootArcAux in
/-- The full closed fourth move, including a possible final upper collision. -/
theorem root_arc {a b c d B C : ℝ} {m : ℕ}
    (hm : 0 < m) (hd : 0 < d) (hda : d < a) (hab : a ≤ b) (hbc : b < c)
    (hbB : b ≤ B) (hBC : B ≤ C) (hCc : C ≤ c)
    (hs : B+C+(m:ℝ)*d = b+c+(m:ℝ)*a)
    (hp : B*C*d^m = b*c*a^m) : RootArc a b c d B C m := by
  have ha := hd.trans hda
  have hc := ((ha.trans_le hab).trans_le hbB).trans_le hBC
  let f (t : ℝ) := d + (a-d) * (1-t)^2
  let w (t : ℝ) := B - m * (f t - d)
  have hf : ContDiffOn ℝ ∞ f (Icc 0 1) :=
    contDiffOn_const.add (contDiffOn_const.mul ((contDiffOn_const.sub contDiffOn_id).pow 2))
  have hw : ContDiffOn ℝ ∞ w (Icc 0 1) :=
    contDiffOn_const.sub (contDiffOn_const.mul (hf.sub contDiffOn_const))
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hf₀ : f 0 = a := by dsimp [f]; ring
  have hf₁ : f 1 = d := by dsimp [f]; ring
  have hanti : AntitoneOn f (Icc 0 1) := by
    intro s hs' t ht hst
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (sub_le_sub_left hst 1) 2)
      (sub_nonneg.mpr hda.le))
  have hfd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : d ≤ f t :=
    hf₁.symm.le.trans (hanti ht h₁ ht.2)
  have hfa (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t ≤ a :=
    (hanti h₀ ht ht.1).trans hf₀.le
  have hwd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : d < w t := by
    have hle := mul_le_mul_of_nonneg_left (hfa t ht) (Nat.cast_nonneg (α := ℝ) m)
    dsimp [w]
    linarith only [hs, hCc, hab, hda, hle]
  have hwb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : w t ≤ B :=
    sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hfd t ht)))
  obtain ⟨g, h, hg, hh, hroots⟩ := smooth_roots hm hd hda hc hBC hf hw
    (fun _ => rfl) (fun _ => rfl) hfd hwd hwb
  have hsum (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      g t + h t + m * f t = b+c+m*a := by
    rw [(hroots t ht).2.2.1]
    dsimp [w]
    linarith only [hs]
  have hprod (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      g t * h t * (f t)^m = b*c*a^m := (hroots t ht).2.2.2.trans hp
  have hbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      g t + h t ≤ 2*C := by
    rw [(hroots t ht).2.2.1]
    linarith only [hwb t ht, hBC]
  obtain ⟨hg₀, hh₀⟩ : g 0 = b ∧ h 0 = c := by
    apply ordered_pair (hroots 0 h₀).1 hbc.le
    · exact add_right_cancel (show g 0 + h 0 + m*a = b+c+m*a by
        rw [← hsum 0 h₀, hf₀])
    · apply mul_right_cancel₀ (pow_pos ha m).ne'
      rw [← hprod 0 h₀, hf₀]
  obtain ⟨hg₁, hh₁⟩ : g 1 = B ∧ h 1 = C := by
    apply ordered_pair (hroots 1 h₁).1 hBC
    · rw [(hroots 1 h₁).2.2.1]
      simp [w, hf₁]
    · apply mul_right_cancel₀ (pow_pos hd m).ne'
      rw [← (hroots 1 h₁).2.2.2, hf₁]
  have hgb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : b ≤ g t := by
    have hle : g t + h t ≤ 2*c := by linarith only [hbound t ht, hCc]
    exact (move_inward hm (hd.trans_le (hfd t ht)) (hfa t ht)
      ((hfa t ht).trans hab) (hc.le.trans hCc) hle (hsum t ht) (hprod t ht)).1
  have hmono (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
      (hst : s ≤ t) : g s ≤ g t ∧ h t ≤ h s := by
    have hCh := (hroots s hs').2.1
    have hle : g t + h t ≤ 2*h s := by linarith only [hbound t ht, hCh]
    exact move_inward hm (hd.trans_le (hfd t ht)) (hanti hs' ht hst)
      (((hfa t ht).trans hab).trans (hgb s hs')) (hc.le.trans hCh) hle
      ((hsum t ht).trans (hsum s hs').symm) ((hprod t ht).trans (hprod s hs').symm)
  exact ⟨f, g, h, hf, hg, hh, hf₀, hg₀, hh₀, hf₁, hg₁, hh₁, hanti,
    fun s hs' t ht hst => (hmono s hs' t ht hst).1,
    fun s hs' t ht hst => (hmono s hs' t ht hst).2,
    fun t ht => ⟨hsum t ht, hprod t ht⟩⟩

end KL

#print axioms KL.root_arc
end

/- ======== 14   KLSquareArc ======== -/

/-!
# Quadratic estimates along moving blocks
-/

noncomputable section
namespace KL.Square
open List Set
open Smooth (unitTime)

variable {M K : ℝ} {x : List ℝ}

lemma of_curve (p : ℝ → List ℝ) (hk : 0 ≤ K)
    (hc : ContinuousOn (fun t => sqRank M (p t)) unitTime)
    (hn : ∀ t ∈ unitTime, NN (p t))
    (hstep : (p 1).sum ≤ M → ∀ s ∈ unitTime, ∀ t ∈ unitTime, s ≤ t →
      Step M K (p s) (p t)) :
    Stable M (p 0) (p 1) := by
  intro w hw hm
  rw [sum_append] at hm
  have hm' : (p 1).sum ≤ M :=
    (le_add_of_nonneg_right (List.sum_nonneg hw)).trans hm
  obtain ⟨α,hd,hmono,ha,h₀,h₁⟩ := Smooth.clock (a := 0) (b := 1) zero_le_one
  let g (t : ℝ) := (p (α t) ++ w).mergeSort (fun a b => decide (a ≥ b))
  have hs (t : ℝ) : (g t).Pairwise (· ≥ ·) := sorted_mergeSort' (· ≥ ·) _
  have hp (t : ℝ) : p (α t) ++ w ~ g t := (mergeSort_perm _ _).symm
  refine ⟨K,g,hk,?_,?_,?_,?_,?_,fun t => ⟨hs t,(nn_append.mpr ⟨hn _ (ha t),hw⟩).perm (hp t)⟩,?_⟩
  · have he : (fun t => sqRank M (g t)) = fun t => sqRank M (p (α t)) + sqRank M w := by
      funext t
      rw [← sqRank_perm (hp t),sqRank_append]
    rw [he]
    exact (hc.comp_continuous hd.continuous ha).add continuous_const
  · intro t ht
    dsimp only [g]
    rw [h₀ _ ht,h₀ _ le_rfl]
  · intro t ht
    dsimp only [g]
    rw [h₁ _ ht,h₁ _ le_rfl]
  · simpa only [h₀ 0 le_rfl] using hp 0
  · simpa only [h₁ 1 le_rfl] using hp 1
  · intro s t hst
    exact ((hstep hm' _ (ha s) _ (ha t) (hmono hst)).append hk w).perm
      (hp s) (hp t) (hs s) (hs t)

lemma Stable.refl (M : ℝ) (hx : NN x) : Stable M x x := by
  apply of_curve (p := fun _ => x) (K := 0) le_rfl continuousOn_const (fun _ _ => hx)
  intro _ s _ t _ _
  exact ⟨fun _ _ => le_rfl,le_rfl,Matched.refl (by simp) _⟩

lemma step_one {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hM : c+δ ≤ M) :
    Step M 2 [c] [c+δ] := by
  have h := sq_first hc hδ hM
  refine ⟨arcL₁ hc hδ,by linarith only [h,sq_nonneg δ],.cons ?_ .nil⟩
  simpa using h

lemma step_two (M : ℝ) {b c δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hbc : b+δ ≤ c-δ) :
    Step M 2 [b,c] [b+δ,c-δ] := by
  have h := sq_second M hδ hbc
  refine ⟨arcL₂ hb hδ hbc,by linarith only [h,sq_nonneg δ],.cons ?_ (.cons ?_ .nil)⟩
  · simpa using h
  · simpa using h

lemma first (M : ℝ) {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) : Stable M [c] [c+δ] := by
  let f (t : ℝ) := c+δ*t
  have hf : Monotone f := fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_left h hδ)
  have hn (t : ℝ) (ht : t ∈ unitTime) : 0 ≤ f t := add_nonneg hc (mul_nonneg hδ ht.1)
  have he : Stable M [f 0] [f 1] := by
    apply of_curve (p := fun t => [f t]) (K := 2) (by norm_num)
    · simp only [sqRank,sqSum,sum_cons,sum_nil,map_cons,map_nil,f]
      fun_prop
    · intro t ht
      simp [hn _ ht]
    · intro hm s hs t ht hst
      have h' : f t ≤ M := (hf ht.2).trans (by simpa using hm)
      have h := step_one (hn s hs) (sub_nonneg.mpr (hf hst))
        (show f s+(f t-f s) ≤ M by simpa)
      rwa [add_sub_cancel] at h
  simpa [f] using he

lemma second (M : ℝ) {b c δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hbc : b+δ ≤ c-δ) :
    Stable M [b,c] [b+δ,c-δ] := by
  let f (t : ℝ) := b+δ*t
  let g (t : ℝ) := c-δ*t
  have hf : Monotone f := fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_left h hδ)
  have hn (t : ℝ) (ht : t ∈ unitTime) : 0 ≤ f t := add_nonneg hb (mul_nonneg hδ ht.1)
  have hfg (t : ℝ) (ht : t ∈ unitTime) : f t ≤ g t := by
    dsimp [f,g]
    linarith only [hbc,mul_le_mul_of_nonneg_left ht.2 hδ]
  have he : Stable M [f 0,g 0] [f 1,g 1] := by
    apply of_curve (p := fun t => [f t,g t]) (K := 2) (by norm_num)
    · simp only [sqRank,sqSum,sum_cons,sum_nil,map_cons,map_nil,f,g]
      fun_prop
    · intro t ht
      simp [hn t ht,(hn t ht).trans (hfg t ht)]
    · intro _ s hs t ht hst
      have he' : g s - (f t - f s) = g t := by dsimp [g,f]; ring
      have h := step_two M (hn s hs) (sub_nonneg.mpr (hf hst))
        (by rw [add_sub_cancel,he']; exact hfg t ht)
      rwa [add_sub_cancel,he'] at h
  simpa [f,g] using he

end KL.Square
end

/- ======== 15   KLFlow ======== -/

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

/- ======== 16   KLFiniteMotionSteps ======== -/

/-!
# Maximal steps for the two multiplicative moves

The common lower level decreases until a prescribed floor or a target
constraint is reached. The feasible set is compact even at a collision
of the two upper entries.
-/

noncomputable section
namespace KL.FiniteMotion
open Set List

variable {a b c M l T : ℝ} {m : ℕ}

lemma ratio_iff {d v u : ℝ} (hd : 0 < d) :
    v * d^m = u * a^m ↔ v = u * (a/d)^m := by
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_pos hd m).ne']

private lemma step₂ (ha : 0 < a) (hl : l < a) (hac : a ≤ c)
    (hm : 0 < m) (hs : c + (m:ℝ)*a < T) :
    ∃ d C : ℝ, l ≤ d ∧ d < a ∧ c ≤ C ∧ C*d^m = c*a^m ∧ C + (m:ℝ)*d ≤ T := by
  obtain ⟨C,δ,hδ,hδa,_,h⟩ := flow2 ha hac hm (sub_pos.mpr hs)
  let t := min δ (a-l)
  have ht : 0 < t := lt_min hδ (sub_pos.mpr hl)
  have htδ : t ≤ δ := min_le_left _ _
  have hta := htδ.trans_lt hδa
  obtain ⟨_,he,_,hgain,hbound⟩ := h t ⟨ht.le,htδ⟩
  have hl' : t ≤ a-l := min_le_right _ _
  refine ⟨a-t,C t,by linarith only [hl'],sub_lt_self a ht,?_,
    (ratio_iff (sub_pos.mpr hta)).mpr he,by linarith only [hbound]⟩
  linarith only [hgain ht, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) ht.le]

lemma endpoint₂ (ha : 0 < a) (hl : l < a) (hl0 : 0 ≤ l) (hac : a ≤ c)
    (hm : 0 < m) (hs : c + (m:ℝ)*a < T) :
    ∃ d C : ℝ, 0 < d ∧ d < a ∧ l ≤ d ∧ c ≤ C ∧ C*d^m = c*a^m ∧
      C + (m:ℝ)*d ≤ T ∧ (C + (m:ℝ)*d = T ∨ d = l) := by
  let S := ((Icc l a) ×ˢ Icc c T) ∩
    ({p : ℝ × ℝ | p.2 * p.1^m = c*a^m} ∩ {p : ℝ × ℝ | p.2 + (m:ℝ)*p.1 ≤ T})
  have hcomp : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const))
  have bound {d C : ℝ} (hld : l ≤ d) (hs' : C + (m:ℝ)*d ≤ T) : C ≤ T :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) (hl0.trans hld))).trans hs'
  obtain ⟨u,V,hlu,hua,hcV,hVe,hVs⟩ := step₂ ha hl hac hm hs
  have hu : (u,V) ∈ S := ⟨⟨⟨hlu,hua.le⟩,hcV,bound hlu hVs⟩,hVe,hVs⟩
  obtain ⟨⟨d,C⟩,⟨⟨⟨hld,_⟩,hcC,_⟩,he,hb⟩,hmin⟩ :=
    hcomp.exists_isMinOn ⟨_,hu⟩ continuous_fst.continuousOn
  have hda : d < a := lt_of_le_of_lt (hmin hu) hua
  change C*d^m = c*a^m at he
  change C + (m:ℝ)*d ≤ T at hb
  have hd : 0 < d := by
    refine lt_of_le_of_ne (hl0.trans hld) ?_
    intro hh
    rw [← hh, zero_pow hm.ne', mul_zero] at he
    exact (mul_pos (ha.trans_le hac) (pow_pos ha m)).ne he
  refine ⟨d,C,hd,hda,hld,hcC,he,hb,?_⟩
  by_contra! hbad
  obtain ⟨v,W,hlv,hvd,hCW,hWe,hWs⟩ := step₂ hd (lt_of_le_of_ne hld hbad.2.symm)
    (hda.le.trans (hac.trans hcC)) hm (lt_of_le_of_ne hb hbad.1)
  have hw : (v,W) ∈ S :=
    ⟨⟨⟨hlv,(hvd.trans hda).le⟩,hcC.trans hCW,bound hlv hWs⟩,hWe.trans he,hWs⟩
  exact hvd.not_ge (hmin hw)

private lemma step₃ (ha : 0 < a) (hl : l < a) (hab : a ≤ b)
    (hb : b < M) (hc : M < c) (hm : 0 < m) :
    ∃ d B C : ℝ, l ≤ d ∧ d < a ∧ b ≤ B ∧ B ≤ M ∧ M ≤ C ∧ C ≤ c ∧
      B+C+(m:ℝ)*d = b+c+(m:ℝ)*a ∧ B*C*d^m = b*c*a^m := by
  obtain ⟨B,C,δ,hδ,hδa,_,hC,h⟩ := flow3 ha hab hb hc hm
  have hdec : StrictAntiOn C (Icc (0:ℝ) δ) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (h t ht).2.2.2.2.2.2.1.continuousAt.continuousWithinAt)
    intro t ht
    obtain ⟨haB,hBM,hMC,_,_,_,hder,_⟩ := h t (interior_subset ht)
    rw [hder.deriv, neg_mul, neg_mul, neg_div]
    rw [interior_Icc] at ht
    have hleft : 0 < a-t := sub_pos.mpr (ht.2.trans hδa)
    have hright : 0 < C t - B t := sub_pos.mpr (hBM.trans hMC)
    have hlow : 0 < B t - (a-t) := by linarith [ht.1]
    have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
    have hp := ha.trans_le (hab.trans (hb.le.trans hMC.le))
    exact neg_neg_of_pos (by positivity)
  let t := min δ (a-l)
  have ht : 0 < t := lt_min hδ (sub_pos.mpr hl)
  have htδ : t ≤ δ := min_le_left _ _
  have hta := htδ.trans_lt hδa
  obtain ⟨_,hBM,hMC,hadd,he,_⟩ := h t ⟨ht.le,htδ⟩
  have hle : C t ≤ c :=
    (hdec (left_mem_Icc.mpr hδ.le) ⟨ht.le,htδ⟩ ht).le.trans_eq hC
  have hl' : t ≤ a-l := min_le_right _ _
  refine ⟨a-t,B t,C t,by linarith only [hl'],sub_lt_self a ht,?_,hBM.le,hMC.le,hle,
    by linarith only [hadd],(ratio_iff (sub_pos.mpr hta)).mpr he⟩
  linarith only [hadd,hle,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) ht.le]

lemma endpoint₃ (ha : 0 < a) (hl : l < a) (hl0 : 0 ≤ l) (hab : a ≤ b)
    (hb : b < M) (hc : M < c) (hm : 0 < m) :
    ∃ d B C : ℝ, 0 < d ∧ d < a ∧ l ≤ d ∧ b ≤ B ∧ B ≤ M ∧ M ≤ C ∧ C ≤ c ∧
      B+C+(m:ℝ)*d = b+c+(m:ℝ)*a ∧ B*C*d^m = b*c*a^m ∧
      (B = M ∨ C = M ∨ d = l) := by
  let S := (Icc l a ×ˢ (Icc b M ×ˢ Icc M c)) ∩
    ({p : ℝ × ℝ × ℝ | p.2.1+p.2.2+(m:ℝ)*p.1 = b+c+(m:ℝ)*a} ∩
      {p : ℝ × ℝ × ℝ | p.2.1*p.2.2*p.1^m = b*c*a^m})
  have hcomp : IsCompact S := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const))
  obtain ⟨u,V,W,hlu,hua,hbV,hVM,hMW,hWc,hadd,hprod⟩ := step₃ ha hl hab hb hc hm
  have hu : (u,V,W) ∈ S :=
    ⟨⟨⟨hlu,hua.le⟩,⟨hbV,hVM⟩,hMW,hWc⟩,hadd,hprod⟩
  obtain ⟨⟨d,B,C⟩,⟨⟨⟨hld,_⟩,⟨hbB,hBM⟩,hMC,hCc⟩,hs,he⟩,hmin⟩ :=
    hcomp.exists_isMinOn ⟨_,hu⟩ continuous_fst.continuousOn
  have hda : d < a := lt_of_le_of_lt (hmin hu) hua
  change B+C+(m:ℝ)*d = b+c+(m:ℝ)*a at hs
  change B*C*d^m = b*c*a^m at he
  have hd : 0 < d := by
    refine lt_of_le_of_ne (hl0.trans hld) ?_
    intro hh
    rw [← hh,zero_pow hm.ne',mul_zero] at he
    exact (mul_pos (mul_pos (ha.trans_le hab) (ha.trans_le
      (hab.trans (hb.le.trans hc.le)))) (pow_pos ha m)).ne he
  refine ⟨d,B,C,hd,hda,hld,hbB,hBM,hMC,hCc,hs,he,?_⟩
  by_contra! hbad
  obtain ⟨v,X,Y,hlv,hvd,hBX,hXM,hMY,hYC,hXs,hXe⟩ := step₃ hd
    (lt_of_le_of_ne hld hbad.2.2.symm) (hda.le.trans (hab.trans hbB))
    (lt_of_le_of_ne hBM hbad.1) (lt_of_le_of_ne hMC hbad.2.1.symm) hm
  have hw : (v,X,Y) ∈ S :=
    ⟨⟨⟨hlv,(hvd.trans hda).le⟩,⟨hbB.trans hBX,hXM⟩,hMY,hYC.trans hCc⟩,hXs.trans hs,hXe.trans he⟩
  exact hvd.not_ge (hmin hw)

end KL.FiniteMotion

#print axioms KL.FiniteMotion.endpoint₂
#print axioms KL.FiniteMotion.endpoint₃
end

/- ======== 17   KLFiniteChainBasic ======== -/

/-!
# Counting algebraic moves

A chain of length zero is a permutation. A successor step applies exactly
one of the four elementary moves to an arbitrary sublist, leaving the other
coordinates unchanged. Repeated copies of the lower entry in a block move
are moved simultaneously.
-/

noncomputable section
namespace KL
open List

inductive AlgebraicMove : List ℝ → List ℝ → Prop
  | first {c δ : ℝ} : 0 ≤ c → 0 ≤ δ → AlgebraicMove [c] [c+δ]
  | second {b c δ : ℝ} : 0 ≤ b → 0 ≤ δ → b+δ ≤ c-δ →
      AlgebraicMove [b,c] [b+δ,c-δ]
  | third {a c d C : ℝ} {m : ℕ} : 0 < m → 0 < d → d < a → a ≤ c → c ≤ C →
      C*d^m = c*a^m → AlgebraicMove (c :: replicate m a) (C :: replicate m d)
  | fourth {a b c d B C : ℝ} {m : ℕ} :
      0 < m → 0 < d → d < a → a ≤ b → b < c → b ≤ B → B ≤ C → C ≤ c →
      B+C+(m:ℝ)*d = b+c+(m:ℝ)*a → B*C*d^m = b*c*a^m →
      AlgebraicMove (b :: c :: replicate m a) (B :: C :: replicate m d)

inductive MoveChain : ℕ → List ℝ → List ℝ → Prop
  | zero {x y : List ℝ} (hx : NN x) (hp : x ~ y) : MoveChain 0 x y
  | step {k : ℕ} {x z A B w y : List ℝ} (prev : MoveChain k x z)
      (input : z ~ (A ++ w)) (move : AlgebraicMove A B) (hw : NN w)
      (output : (B ++ w) ~ y) : MoveChain (k+1) x y

variable {R : List ℝ → List ℝ → Prop} {x y z w : List ℝ} {k l m : ℕ} {a : ℝ}

lemma AlgebraicMove.realize (h : AlgebraicMove x y) (hR : RichMoves R) : R x y := by
  cases h with
  | first h d => exact hR.first h d
  | second h d le => exact hR.second h d le
  | third hm hd ha hc hC eq => exact hR.third hm hd ha hc hC eq
  | fourth hm hd ha hb hc hB le hC add prod =>
      exact hR.fourth hm hd ha hb hc hB le hC add prod

lemma AlgebraicMove.length_eq (h : AlgebraicMove x y) : x.length = y.length := by
  cases h <;> simp

lemma AlgebraicMove.nn_left (h : AlgebraicMove x y) : NN x := by
  cases h with
  | first h d => simpa [NN] using h
  | second h d le => simp only [NN,mem_cons,not_mem_nil,or_false]; rintro u (rfl|rfl) <;> linarith
  | third hm hd ha hc hC eq =>
      exact nn_cons.mpr ⟨hd.le.trans (ha.le.trans hc), NN.repl (hd.le.trans ha.le) _⟩
  | fourth hm hd ha hb hc hB le hC add prod =>
      have hb0 := hd.le.trans (ha.le.trans hb)
      exact nn_cons.mpr ⟨hb0,nn_cons.mpr ⟨hb0.trans hc.le,NN.repl (hd.le.trans ha.le) _⟩⟩

namespace MoveChain

lemma single (h : AlgebraicMove x y) (hw : NN w) : MoveChain 1 (x ++ w) (y ++ w) :=
  step (.zero (nn_append.mpr ⟨h.nn_left,hw⟩) (.refl _)) (.refl _) h hw (.refl _)

lemma realize (h : MoveChain k x y) (hR : RichMoves R) : R x y := by
  induction h with
  | zero hx hp => exact hR.perm (hR.refl hx) (.refl _) hp
  | step _ p g hw q ih =>
      exact hR.trans ih (hR.perm (hR.append (g.realize hR) hw) p.symm q)

lemma length_eq (h : MoveChain k x y) : x.length = y.length := by
  induction h with
  | zero _ hp => exact hp.length_eq
  | step _ hp g _ hq ih =>
      rw [ih,hp.length_eq,← hq.length_eq,length_append,length_append,g.length_eq]

lemma perm_left (h : MoveChain k x y) (hp : x ~ z) : MoveChain k z y := by
  induction h generalizing z with
  | zero hx hq => exact zero (hx.perm hp) (hp.symm.trans hq)
  | step _ p g hw q ih => exact step (ih hp) p g hw q

lemma perm_right (h : MoveChain k x y) (hp : y ~ z) : MoveChain k x z := by
  cases h with
  | zero hx hq => exact zero hx (hq.trans hp)
  | step prev p g hw q => exact step prev p g hw (q.trans hp)

lemma trans (h : MoveChain k x y) (g : MoveChain l y z) : MoveChain (k+l) x z := by
  induction g with
  | zero _ hp => exact h.perm_right hp
  | step _ p e hw q ih => exact step (ih h) p e hw q

lemma append (h : MoveChain k x y) (hw : NN w) : MoveChain k (x ++ w) (y ++ w) := by
  induction h with
  | zero hx hp => exact zero (nn_append.mpr ⟨hx,hw⟩) (hp.append_right _)
  | step _ p g ht q ih =>
      exact step ih (by simpa only [append_assoc] using p.append_right w) g
        (nn_append.mpr ⟨ht,hw⟩) (by simpa only [append_assoc] using q.append_right w)

lemma cons (h : MoveChain k x y) (ha : 0 ≤ a) : MoveChain k (a :: x) (a :: y) := by
  have hn : NN [a] := by simpa [NN] using ha
  exact ((h.append hn).perm_left (perm_append_comm (l₁ := x) (l₂ := [a]))).perm_right
    (perm_append_comm (l₁ := y) (l₂ := [a]))

end MoveChain

/-- Number of distinct strictly positive coordinate values. -/
def levelCount (x : List ℝ) : ℕ := (x.toFinset.filter (fun u => 0 < u)).card

lemma levelCount_perm (hp : x ~ y) : levelCount x = levelCount y := by
  have h : x.toFinset = y.toFinset := by ext u; simp [hp.mem_iff]
  simp only [levelCount,h]

lemma levelCount_le_length (x : List ℝ) : levelCount x ≤ x.length :=
  (Finset.card_filter_le _ _).trans (toFinset_card_le x)

lemma levelCount_cons (a : ℝ) (x : List ℝ) :
    levelCount x ≤ levelCount (a :: x) ∧ levelCount (a :: x) ≤ levelCount x + 1 := by
  unfold levelCount
  rw [toFinset_cons,Finset.filter_insert]
  by_cases ha : 0 < a
  · rw [if_pos ha]
    exact ⟨Finset.card_le_card (Finset.subset_insert _ _),Finset.card_insert_le _ _⟩
  rw [if_neg ha]
  omega

lemma levelCount_repl (hm : 0 < m) (a : ℝ) (w : List ℝ) :
    levelCount (replicate m a ++ w) = levelCount (a :: w) := by
  have h : (replicate m a ++ w).toFinset = (a :: w).toFinset := by
    ext u
    simp [mem_replicate,hm.ne']
  simp only [levelCount,h]

lemma levelCount_repl_new (hm : 0 < m) (ha : 0 < a) (h : a ∉ w) :
    levelCount (replicate m a ++ w) = levelCount w + 1 := by
  rw [levelCount_repl hm]
  unfold levelCount
  rw [toFinset_cons,Finset.filter_insert,if_pos ha,Finset.card_insert_of_notMem]
  simp [h]

end KL

#print axioms KL.MoveChain.realize
end

/- ======== 18   KLFiniteChainBudget ======== -/

/-!
# A decreasing budget for block collisions

At a cut M, count the distinct positive values u below the cut with at
least two entries in [u,M). This omits a unique largest entry below M.
The count can only drop as the cut decreases. Subtracting one more level
accounts for the block that survives the final move.
-/

noncomputable section
namespace KL.Counted
open List

variable {x y w : List ℝ} {a b c M U : ℝ} {m : ℕ}

def lowerLevels (x : List ℝ) (M : ℝ) : Finset ℝ :=
  x.toFinset.filter fun u => 0 < u ∧ u < M

def countBelow (x : List ℝ) (M : ℝ) : ℕ := (lowerLevels x M).card

def band (x : List ℝ) (u M : ℝ) : List ℝ :=
  x.filter fun v => decide (u ≤ v ∧ v < M)

def reserve (x : List ℝ) (M : ℝ) : ℕ :=
  ((lowerLevels x M).filter fun u => 2 ≤ (band x u M).length).card

def budget (x : List ℝ) (M : ℝ) : ℕ := reserve x M - 1

@[simp] lemma mem_lowerLevels {u : ℝ} :
    u ∈ lowerLevels x M ↔ u ∈ x ∧ 0 < u ∧ u < M := by simp [lowerLevels]

lemma countBelow_le (x : List ℝ) (M : ℝ) : countBelow x M ≤ levelCount x := by
  apply Finset.card_le_card
  intro u hu
  obtain ⟨hu,hu0,_⟩ := mem_lowerLevels.mp hu
  exact Finset.mem_filter.mpr ⟨mem_toFinset.mpr hu,hu0⟩

lemma countBelow_perm (hp : x ~ y) (M : ℝ) : countBelow x M = countBelow y M := by
  have h : lowerLevels x M = lowerLevels y M := by ext u; simp [hp.mem_iff]
  simp only [countBelow,h]

lemma countBelow_repl (hm : 0 < m) (ha : 0 < a) (haM : a < M) (w : List ℝ) :
    lowerLevels (replicate m a ++ w) M = insert a (lowerLevels w M) := by
  ext u
  by_cases hu : u = a
  · subst u; simp [hm.ne',ha,haM]
  simp [mem_replicate,hu]

lemma countBelow_repl_new (hm : 0 < m) (ha : 0 < a) (haM : a < M) (hw : a ∉ w) :
    countBelow (replicate m a ++ w) M = countBelow w M + 1 := by
  unfold countBelow
  rw [countBelow_repl hm ha haM,Finset.card_insert_of_notMem]
  simp [hw]

lemma countBelow_repl_le (hm : 0 < m) (ha : 0 < a) (haM : a < M) (w : List ℝ) :
    countBelow (replicate m a ++ w) M ≤ countBelow w M + 1 := by
  unfold countBelow
  rw [countBelow_repl hm ha haM]
  exact Finset.card_insert_le _ _

lemma reserve_perm (hp : x ~ y) (M : ℝ) : reserve x M = reserve y M := by
  have h : lowerLevels x M = lowerLevels y M := by ext u; simp [hp.mem_iff]
  have g (u : ℝ) : (band x u M).length = (band y u M).length := (hp.filter _).length_eq
  simp only [reserve,h,g]

lemma reserve_large (hc : M ≤ c) (x : List ℝ) : reserve (c :: x) M = reserve x M := by
  have h : lowerLevels (c :: x) M = lowerLevels x M := by
    ext u
    by_cases hu : u = c
    · subst u; simp [hc.not_gt]
    simp [hu]
  have g (u : ℝ) : band (c :: x) u M = band x u M := by simp [band,hc.not_gt]
  simp only [reserve,h,g]

lemma reserve_mono (x : List ℝ) (h : M ≤ U) : reserve x M ≤ reserve x U := by
  apply Finset.card_le_card
  intro u hentry
  obtain ⟨hu,hb⟩ := Finset.mem_filter.mp hentry
  refine Finset.mem_filter.mpr ⟨?_,hb.trans ?_⟩
  · obtain ⟨hu,hu0,hum⟩ := mem_lowerLevels.mp hu
    exact mem_lowerLevels.mpr ⟨hu,hu0,hum.trans_le h⟩
  clear hu hb hentry
  unfold band
  induction x with
  | nil => simp
  | cons a x ih =>
      by_cases ha : u ≤ a ∧ a < M
      · have ha' : u ≤ a ∧ a < U := ⟨ha.1,ha.2.trans_le h⟩
        simp only [filter_cons,decide_eq_true_eq,if_pos ha,if_pos ha',length_cons]
        omega
      simp only [filter_cons,decide_eq_true_eq,if_neg ha]
      split <;> (try simp only [length_cons]) <;> omega

lemma reserve_cons_le (hb : ∀ u ∈ w, u < M → u ≤ b) :
    reserve (b :: w) M ≤ countBelow w M := by
  apply Finset.card_le_card
  intro u hu
  obtain ⟨hu,hbnd⟩ := Finset.mem_filter.mp hu
  obtain ⟨hu,hu0,hum⟩ := mem_lowerLevels.mp hu
  refine mem_lowerLevels.mpr ⟨?_,hu0,hum⟩
  by_contra hw
  have he := (mem_cons.mp hu).resolve_right hw
  subst u
  have hempty : band w b M = [] := by
    unfold band
    rw [filter_eq_nil_iff]
    intro v hv
    simp only [decide_eq_true_eq,not_and]
    exact fun hbv hvM => hw ((hbv.antisymm (hb v hv hvM)).symm ▸ hv)
  have hg : band (b :: w) b M = [b] := by
    unfold band at hempty ⊢
    simp only [filter_cons,decide_eq_true_eq,if_pos (And.intro le_rfl hum),hempty]
  simp [hg] at hbnd

lemma countBelow_le_reserve (hb : b < M) (hw : ∀ u ∈ w, u < M → u ≤ b) :
    countBelow w M ≤ reserve (b :: c :: w) M := by
  apply Finset.card_le_card
  intro u hu
  obtain ⟨hu,hu0,hum⟩ := mem_lowerLevels.mp hu
  refine Finset.mem_filter.mpr ⟨mem_lowerLevels.mpr ⟨mem_cons_of_mem _ (mem_cons_of_mem _ hu),
    hu0,hum⟩,?_⟩
  have hg : 1 ≤ (band w u M).length := length_pos_iff.mpr <|
    ne_nil_of_mem (a := u) (by simp [band,hu,hum])
  have hub := hw u hu hum
  unfold band at *
  simp only [filter_cons,decide_eq_true_eq,hub,hb,and_self,if_true,length_cons]
  split <;> (try simp only [length_cons]) <;> omega

lemma reserve_length (x : List ℝ) (M : ℝ) : reserve x M ≤ x.length - 1 := by
  by_cases hex : ∃ u ∈ x, u < M
  · obtain ⟨b,w,hp,_,hbd⟩ := peak_split (fun u => u < M) hex
    rw [reserve_perm hp,hp.length_eq,length_cons,Nat.add_sub_cancel]
    exact (reserve_cons_le hbd).trans ((countBelow_le w M).trans (levelCount_le_length w))
  have hempty : lowerLevels x M = ∅ := by
    ext u
    simp only [mem_lowerLevels,Finset.notMem_empty,iff_false]
    exact fun h => hex ⟨u,h.1,h.2.2⟩
  simp [reserve,hempty]

lemma reserve_length_equal (hx : NN x) (hl : L x y) (hs : x.sum = y.sum)
    (hne : x ≠ []) (hm : M ∈ y) : reserve x M ≤ x.length - 2 := by
  have hex : ∃ c ∈ x, M ≤ c := by
    by_cases h : M ∈ x
    · exact ⟨M,h,le_rfl⟩
    obtain ⟨c,hc,hle⟩ := large_entry hx hl hs hne hm h
    exact ⟨c,hc,hle.le⟩
  obtain ⟨c,hc,hMc⟩ := hex
  have hp := perm_cons_erase hc
  rw [reserve_perm hp,reserve_large hMc,hp.length_eq,length_cons]
  have h := reserve_length (x.erase c) M
  omega

end KL.Counted

#print axioms KL.Counted.reserve_length_equal
end

/- ======== 19   KLFiniteChainBatch ======== -/

/-!
# Charging batch collisions to lost levels

Each collision removes one positive level from the untouched tail.
The final step can create at most one new level in the budget, since
the upper survivor is ignored.
-/

noncomputable section
namespace KL.Counted
open List FiniteMotion

variable {x y z w : List ℝ} {a b c d M : ℝ} {m : ℕ}

def Filled (x y : List ℝ) (M : ℝ) (N : ℕ) : Prop :=
  ∃ (k : ℕ) (z : List ℝ), MoveChain k x z ∧ NN z ∧ L z y ∧
    z.sum = y.sum ∧ k + budget z M ≤ N

def Hit (x y : List ℝ) (M : ℝ) (N : ℕ) : Prop :=
  ∃ (k : ℕ) (u : List ℝ), MoveChain k x (M :: u) ∧ NN (M :: u) ∧ L (M :: u) y ∧
    (M :: u).sum = y.sum ∧ k + budget u M ≤ N

private lemma floor_level (p : ℝ → Prop) (ha : 0 < a) (hw : ∀ u ∈ w, p u → u < a) :
    ∃ l : ℝ, l < a ∧ 0 ≤ l ∧ (∀ u ∈ w, p u → u ≤ l) ∧ (0 < l → l ∈ w) := by
  by_cases hex : ∃ u ∈ w, 0 < u ∧ p u
  · obtain ⟨l,hl,⟨hl0,hp⟩,hmax⟩ := peak (fun u => 0 < u ∧ p u) hex
    refine ⟨l,hw l hl hp,hl0.le,?_,fun _ => hl⟩
    intro u hu hpu
    rcases le_or_gt u 0 with he|he
    · exact he.trans hl0.le
    exact hmax u hu ⟨he,hpu⟩
  exact ⟨0,ha,le_rfl,fun u hu hp => le_of_not_gt fun h => hex ⟨u,hu,h,hp⟩,
    fun h => False.elim (lt_irrefl _ h)⟩

private lemma merge (p : ℝ → Prop) (hd : 0 < d) (hm : 0 < m)
    (hwd : ∀ u ∈ w, p u → u ≤ d) (hit : d ∈ w) :
    ∃ (m' : ℕ) (w' : List ℝ), 0 < m' ∧ w'.length < w.length ∧
      (replicate m d ++ w) ~ (replicate m' d ++ w') ∧
      levelCount w = levelCount w' + 1 ∧
      (∀ U : ℝ, d < U → countBelow w U = countBelow w' U + 1) ∧ ∀ u ∈ w', p u → u < d := by
  obtain ⟨a,k,w',_,rfl,hk,hp,hrest⟩ := bunch (x := w) (fun u => u = d) ⟨d,hit,hd,rfl⟩
  have hlen := hp.length_eq
  simp only [length_append,length_replicate] at hlen
  refine ⟨m+k,w',by omega,by omega,?_,?_,?_,?_⟩
  · rw [replicate_add,append_assoc]
    exact hp.append_left _
  · rw [levelCount_perm hp,levelCount_repl_new hk hd]
    exact fun h => (lt_irrefl _ (hrest _ h rfl))
  · intro U hU
    rw [countBelow_perm hp,countBelow_repl_new hk hd hU]
    exact fun h => (lt_irrefl _ (hrest _ h rfl))
  intro u hu hpu
  have he := hwd u (hp.mem_iff.mpr (mem_append_right _ hu)) hpu
  rcases he.eq_or_lt with h|h
  · exact hrest u hu h
  exact h

/-- Consume all available slack, merging one level at a time. -/
lemma fill_batch {w : List ℝ} {a c : ℝ} {m : ℕ}
    (hy : NN y) (hM : ∀ u ∈ y, u ≤ M)
    (hw : NN w) (hcut : ∀ u ∈ w, u < a) (ha : 0 < a) (hac : a ≤ c)
    (hm : 0 < m) (hl : L (c :: (replicate m a ++ w)) y)
    (hs : (c :: (replicate m a ++ w)).sum < y.sum) :
    Filled (c :: (replicate m a ++ w)) y M (levelCount w + 1) := by
  obtain ⟨l,hla,hl0,hwl,hmem⟩ := floor_level (fun _ => True) ha (fun u hu _ => hcut u hu)
  have hs' : c + (m:ℝ)*a < y.sum - w.sum := by
    simp only [sum_cons,sum_append,sum_replicate,nsmul_eq_mul] at hs
    linarith only [hs]
  obtain ⟨d,C,hd,hda,hld,hcC,he,hbd,hend⟩ := endpoint₂ ha hla hl0 hac hm hs'
  have hwd (u : ℝ) (hu : u ∈ w) : u ≤ d := (hwl u hu trivial).trans hld
  let z := C :: (replicate m d ++ w)
  have hn : NN z := nn_cons.mpr ⟨((ha.le.trans hac).trans hcC),
    nn_append.mpr ⟨NN.repl hd.le _,hw⟩⟩
  have hsum : z.sum = C + (m:ℝ)*d + w.sum := by
    simp only [z,sum_cons,sum_append,sum_replicate,nsmul_eq_mul,add_assoc]
  have hL : L z y := by
    apply barrier hn hy hd.le hM (by linarith only [hsum,hbd])
    · intro t ht htd
      dsimp only [z]
      rw [preserve2 w ht htd hda.le hac (hac.trans hcC) ((ratio_iff hd).mp he)]
      exact hl t ht
    · exact at_most_one _ (cut_repl (fun u hu _ => hwd u hu) _)
  have hr : MoveChain 1 (c :: (replicate m a ++ w)) z :=
    .single (.third hm hd hda hac hcC he) hw
  by_cases hfull : z.sum = y.sum
  · refine ⟨1,z,hr,hn,hL,hfull,?_⟩
    have htail : ∀ u ∈ replicate m d ++ w, u < M → u ≤ C :=
      fun u hu huM => (cut_repl (fun v hv _ => hwd v hv) m u hu huM).trans
        (hda.le.trans (hac.trans hcC))
    have h₁ : reserve z M ≤ levelCount (replicate m d ++ w) :=
      (reserve_cons_le htail).trans (countBelow_le _ _)
    rw [levelCount_repl hm] at h₁
    have h₂ := (levelCount_cons d w).2
    unfold budget
    omega
  have hit : d ∈ w := by
    rcases hend with h|h
    · exact False.elim (hfull (by linarith only [hsum,h]))
    exact h.symm ▸ hmem (h ▸ hd)
  obtain ⟨m',w',hm',hw',hp,hcount,_,hsmall⟩ :=
    merge (fun _ => True) hd hm (fun u hu _ => hwd u hu) hit
  have hp' : z ~ C :: (replicate m' d ++ w') := hp.cons _
  have nn := (nn_append.mp (nn_cons.mp (hn.perm hp')).2).2
  have hs'' : (C :: (replicate m' d ++ w')).sum < y.sum := by
    rw [← hp'.sum_eq]
    exact lt_of_le_of_ne (hL.sum_le hn hy) hfull
  have hrec := fill_batch hy hM nn (fun u hu => hsmall u hu trivial) hd
    (hda.le.trans (hac.trans hcC)) hm' (hL.perm hp' (.refl _)) hs''
  obtain ⟨k,v,hr',hn',hl',he',hc'⟩ := hrec
  exact ⟨1+k,v,hr.trans (hr'.perm_left hp'.symm),hn',hl',he',by omega⟩
termination_by w.length
decreasing_by exact hw'

/-- Preserve total mass while bringing a distinguished entry to the
target maximum. The lower block may meet another level first. -/
lemma hit_batch {w : List ℝ} {a b c : ℝ} {m : ℕ}
    (hy : NN y) (hM : ∀ u ∈ y, u ≤ M)
    (hw : NN w) (hcut : ∀ u ∈ w, u < M → u < a) (ha : 0 < a) (hab : a ≤ b)
    (hb : b < M) (hc : M < c) (hm : 0 < m)
    (hl : L (b :: c :: (replicate m a ++ w)) y)
    (hs : (b :: c :: (replicate m a ++ w)).sum = y.sum) :
    Hit (b :: c :: (replicate m a ++ w)) y M (countBelow w M + 1) := by
  obtain ⟨l,hla,hl0,hwl,hmem⟩ := floor_level (fun u => u < M) ha hcut
  obtain ⟨d,B,C,hd,hda,hld,hbB,hBM,hMC,hCc,hadd,he,hend⟩ :=
    endpoint₃ ha hla hl0 hab hb hc hm
  have hwd (u : ℝ) (hu : u ∈ w) (huM : u < M) : u ≤ d := (hwl u hu huM).trans hld
  let z := B :: C :: (replicate m d ++ w)
  have hB : 0 ≤ B := ha.le.trans (hab.trans hbB)
  have hn : NN z := nn_cons.mpr ⟨hB,nn_cons.mpr ⟨hB.trans (hBM.trans hMC),
    nn_append.mpr ⟨NN.repl hd.le _,hw⟩⟩⟩
  have hsum : z.sum = y.sum := by
    simp only [z,sum_cons,sum_append,sum_replicate,nsmul_eq_mul] at hs ⊢
    linarith only [hs,hadd]
  have hL : L z y := by
    apply barrier hn hy hd.le hM hsum.le
    · intro t ht htd
      dsimp only [z]
      rw [preserve3 w ht htd hda.le hab (hb.trans hc).le (hab.trans hbB)
        (hBM.trans hMC) ((ratio_iff hd).mp he)]
      exact hl t ht
    · exact at_most_one _ (cut_large hMC (cut_repl hwd _))
  have hr : MoveChain 1 (b :: c :: (replicate m a ++ w)) z :=
    .single (.fourth hm hd hda hab (hb.trans hc) hbB (hBM.trans hMC) hCc hadd he) hw
  have hdB := hda.le.trans (hab.trans hbB)
  have hbound (u : ℝ) (hu : d ≤ u) :
      1 + budget (u :: (replicate m d ++ w)) M ≤ countBelow w M + 1 := by
    have htail : ∀ v ∈ replicate m d ++ w, v < M → v ≤ u :=
      fun v hv hvM => (cut_repl hwd m v hv hvM).trans hu
    have hdM := (hda.trans_le hab).trans hb
    have h₁ := (reserve_cons_le htail).trans (countBelow_repl_le hm hd hdM w)
    unfold budget
    omega
  by_cases heB : B = M
  · have hp : z ~ M :: C :: (replicate m d ++ w) := by rw [← heB]
    exact ⟨1,_,hr.perm_right hp,hn.perm hp,hL.perm hp (.refl _),hp.sum_eq.symm.trans hsum,
      hbound C (hdB.trans (hBM.trans hMC))⟩
  by_cases heC : C = M
  · have hp : z ~ M :: B :: (replicate m d ++ w) := by rw [← heC]; exact .swap _ _ _
    exact ⟨1,_,hr.perm_right hp,hn.perm hp,hL.perm hp (.refl _),hp.sum_eq.symm.trans hsum,
      hbound B hdB⟩
  have h : d = l := hend.resolve_left heB |>.resolve_left heC
  have hit : d ∈ w := h.symm ▸ hmem (h ▸ hd)
  obtain ⟨m',w',hm',hw',hp,_,hcount',hsmall⟩ := merge (fun u => u < M) hd hm hwd hit
  have hcount := hcount' M (hda.trans_le hab |>.trans hb)
  have hp' : z ~ B :: C :: (replicate m' d ++ w') := (hp.cons C).cons B
  have nn := (nn_append.mp (nn_cons.mp (nn_cons.mp (hn.perm hp')).2).2).2
  have hrec := hit_batch hy hM nn hsmall hd (hda.le.trans (hab.trans hbB))
    (lt_of_le_of_ne hBM heB) (lt_of_le_of_ne hMC (Ne.symm heC)) hm'
    (hL.perm hp' (.refl _)) (hp'.sum_eq.symm.trans hsum)
  obtain ⟨k,v,hr',hn',hl',he',hc'⟩ := hrec
  exact ⟨1+k,v,hr.trans (hr'.perm_left hp'.symm),hn',hl',he',by omega⟩
termination_by w.length
decreasing_by exact hw'

end KL.Counted

#print axioms KL.Counted.fill_batch
#print axioms KL.Counted.hit_batch
end

/- ======== 20   KLFiniteChainStages ======== -/

/-!
# Bounds for saturation and cancellation
-/

noncomputable section
namespace KL.Counted
open List

variable {x y w : List ℝ} {b c M : ℝ}

lemma fill (hx : NN x) (hy : NN y) (hl : L x y) (hM : ∀ u ∈ y, u ≤ M)
    (hx2 : 2 ≤ x.length) : Filled x y M (x.length - 1) := by
  have hne : x ≠ [] := length_pos_iff.mp (by omega)
  rcases (hl.sum_le hx hy).eq_or_lt with he|hs
  · refine ⟨0,x,.zero hx (.refl _),hx,hl,he,?_⟩
    have h := reserve_length x M
    unfold budget
    omega
  obtain ⟨c,u,hp,hc⟩ := largest hne
  by_cases hex : ∃ a ∈ u, 0 < a ∧ True
  · obtain ⟨a,m,w,ha,_,hm,hq,hw⟩ := bunch _ hex
    have hac := hc a (hq.mem_iff.mpr (mem_append_left _ (mem_replicate.mpr ⟨hm.ne',rfl⟩)))
    have hp' := hp.trans (hq.cons c)
    have nn := (nn_append.mp (nn_cons.mp (hx.perm hp')).2).2
    have h := fill_batch hy hM nn (fun v hv => hw v hv trivial) ha hac hm
      (hl.perm hp' (.refl _)) (hp'.sum_eq.symm.trans_lt hs)
    obtain ⟨k,z,hr,hn,hL,hs',hct⟩ := h
    refine ⟨k,z,hr.perm_left hp'.symm,hn,hL,hs',?_⟩
    have hlen := hp'.length_eq
    simp only [length_cons,length_append,length_replicate] at hlen
    have hle := levelCount_le_length w
    omega
  have hu : ∀ v ∈ u, v ≤ 0 := fun v hv => le_of_not_gt fun hv0 => hex ⟨v,hv,hv0,trivial⟩
  let δ := y.sum - x.sum
  have hd : 0 ≤ δ := (sub_pos.mpr hs).le
  obtain ⟨hc0,hn⟩ := nn_cons.mp (hx.perm hp)
  have hn' : NN ((c+δ) :: u) := nn_cons.mpr ⟨add_nonneg hc0 hd,hn⟩
  have he : ((c+δ) :: u).sum = y.sum := by
    unfold δ
    rw [hp.sum_eq,sum_cons,sum_cons]
    ring
  have hL := barrier hn' hy (a := 0) le_rfl hM he.le
    (fun _ ht ht' => False.elim (ht.not_ge ht')) (at_most_one _ (fun v hv _ => hu v hv))
  have hr : MoveChain 1 (c :: u) ((c+δ) :: u) := .single (.first hc0 hd) hn
  refine ⟨1,_,hr.perm_left hp.symm,hn',hL,he,?_⟩
  have hct := reserve_length ((c+δ) :: u) M
  have hlen := (hr.perm_left hp.symm).length_eq
  unfold budget
  omega

private lemma hit_pair (hx : NN (b :: c :: w)) (hy : NN y)
    (hM : ∀ u ∈ y, u ≤ M) (hb : b < M) (hc : M < c)
    (hw : ∀ u ∈ w, u < M → u ≤ 0) (hs : (b :: c :: w).sum = y.sum) :
    Hit (b :: c :: w) y M 1 := by
  let d := min (M-b) (c-M)
  have hd : 0 < d := lt_min (sub_pos.mpr hb) (sub_pos.mpr hc)
  have hl : b+d ≤ M := by unfold d; linarith only [min_le_left (M-b) (c-M)]
  have hu : M ≤ c-d := by unfold d; linarith only [min_le_right (M-b) (c-M)]
  obtain ⟨hb0,hr⟩ := nn_cons.mp hx
  have hw0 := (nn_cons.mp hr).2
  have hbd := add_nonneg hb0 hd.le
  have hn : NN ((b+d) :: (c-d) :: w) :=
    nn_cons.mpr ⟨hbd,nn_cons.mpr ⟨hbd.trans (hl.trans hu),hw0⟩⟩
  have he : ((b+d) :: (c-d) :: w).sum = y.sum := by
    rw [← hs]
    simp only [sum_cons]
    ring
  have hL := barrier hn hy (a := 0) le_rfl hM he.le
    (fun _ ht ht' => False.elim (ht.not_ge ht')) (at_most_one _ (cut_large hu hw))
  have hr : MoveChain 1 (b :: c :: w) ((b+d) :: (c-d) :: w) :=
    .single (.second hb0 hd.le (hl.trans hu)) hw0
  have hempty : lowerLevels w M = ∅ := by
    ext u
    simp only [mem_lowerLevels,Finset.notMem_empty,iff_false]
    exact fun h => h.2.1.not_ge (hw u h.1 h.2.2)
  have hbound (u : ℝ) (h₀ : 0 ≤ u) : 1 + budget (u :: w) M ≤ 1 := by
    have h := reserve_cons_le (b := u) (M := M) (w := w)
      (fun v hv hvM => (hw v hv hvM).trans h₀)
    simp only [countBelow,hempty,Finset.card_empty] at h
    unfold budget
    omega
  by_cases h : M-b ≤ c-M
  · have heq : M = b+d := by unfold d; rw [min_eq_left h]; ring
    have hp : (b+d) :: (c-d) :: w ~ M :: (c-d) :: w := by rw [heq]
    exact ⟨1,_,hr.perm_right hp,hn.perm hp,hL.perm hp (.refl _),
      hp.sum_eq.symm.trans he,hbound _ (hbd.trans (hl.trans hu))⟩
  have heq : M = c-d := by unfold d; rw [min_eq_right (le_of_not_ge h)]; ring
  have hp : (b+d) :: (c-d) :: w ~ M :: (b+d) :: w := by rw [heq]; exact .swap _ _ _
  exact ⟨1,_,hr.perm_right hp,hn.perm hp,hL.perm hp (.refl _),
    hp.sum_eq.symm.trans he,hbound _ hbd⟩

lemma hit (hx : NN x) (hy : NN y) (hl : L x y)
    (hs : x.sum = y.sum) (hlen : x.length = y.length)
    (hM : ∀ u ∈ y, u ≤ M) (hMy : M ∈ y) : Hit x y M (budget x M + 1) := by
  by_cases hmiss : M ∈ x
  · have hp := perm_cons_erase hmiss
    refine ⟨0,_,.zero hx hp,hx.perm hp,hl.perm hp (.refl _),hp.sum_eq.symm.trans hs,?_⟩
    unfold budget
    rw [reserve_perm hp,reserve_large le_rfl]
    omega
  obtain ⟨b,c,u,hp,hb,hc,hbd⟩ := straddle hx hl hs hlen hM hMy hmiss
  by_cases hex : ∃ a ∈ u, 0 < a ∧ a < M
  · obtain ⟨a,m,w,ha,haM,hm,hq,hw⟩ := bunch (fun v => v < M) hex
    have hab := hbd a (hq.mem_iff.mpr (mem_append_left _ (mem_replicate.mpr ⟨hm.ne',rfl⟩))) haM
    have hp' := hp.trans ((hq.cons c).cons b)
    have nn := (nn_append.mp (nn_cons.mp (nn_cons.mp (hx.perm hp')).2).2).2
    have h := hit_batch hy hM nn hw ha hab hb hc hm
      (hl.perm hp' (.refl _)) (hp'.sum_eq.symm.trans hs)
    obtain ⟨k,z,hr,hn,hL,hs',hct⟩ := h
    refine ⟨k,z,hr.perm_left hp'.symm,hn,hL,hs',?_⟩
    have hnot : a ∉ w := fun h => lt_irrefl _ (hw a h haM)
    have hle := countBelow_le_reserve (c := c) (w := replicate m a ++ w) hb
      (fun v hv hvM => hbd v (hq.mem_iff.mpr hv) hvM)
    rw [countBelow_repl_new hm ha haM hnot,← reserve_perm hp'] at hle
    unfold budget at *
    omega
  have h := hit_pair (hx.perm hp) hy hM hb hc
    (fun v hv hvM => le_of_not_gt fun hpos => hex ⟨v,hv,hpos,hvM⟩)
    (hp.sum_eq.symm.trans hs)
  obtain ⟨k,z,hr,hn,hL,hs',hct⟩ := h
  exact ⟨k,z,hr.perm_left hp.symm,hn,hL,hs',by omega⟩

end KL.Counted

#print axioms KL.Counted.fill
#print axioms KL.Counted.hit
end

/- ======== 21   KLFiniteChain ======== -/

/-!
# Linear length bounds for algebraic generation of the threshold order

For n ≥ 2 at most 2n − 2 moves suffice. When the sums agree, at most
2n − 4 suffice for n ≥ 3. Permutations are free and a block of equal
lower entries moves simultaneously.
-/

noncomputable section
namespace KL
open List

namespace Counted

private lemma singleton_form {x : List ℝ} (h : x.length = 1) : ∃ a : ℝ, x = [a] := by
  cases x with
  | nil => simp at h
  | cons a w =>
      have hw : w = [] := eq_nil_of_length_eq_zero (by simp only [length_cons] at h; omega)
      exact ⟨a,by rw [hw]⟩

lemma equal_chain {x y : List ℝ} {U : ℝ} (hx : NN x) (hy : NN y)
    (hl : L x y) (hs : x.sum = y.sum) (hlen : x.length = y.length)
    (hU : ∀ v ∈ y, v ≤ U) :
    ∃ k : ℕ, MoveChain k x y ∧ k ≤ x.length - 1 + budget x U := by
  by_cases hnil : y = []
  · subst y
    have hx0 : x = [] := eq_nil_of_length_eq_zero hlen
    subst x
    exact ⟨0,.zero hx (.refl _),Nat.zero_le _⟩
  have hn := length_pos_iff.mpr hnil
  by_cases hx1 : x.length = 1
  · obtain ⟨a,rfl⟩ := singleton_form hx1
    obtain ⟨b,rfl⟩ := singleton_form (hlen.symm.trans hx1)
    have he : a = b := by simpa using hs
    subst b
    exact ⟨0,.zero hx (.refl _),Nat.zero_le _⟩
  obtain ⟨M,u,hp,hM⟩ := largest hnil
  have hMy : M ∈ y := hp.mem_iff.mpr mem_cons_self
  have hbd : ∀ v ∈ y, v ≤ M := by
    intro v hv
    rcases mem_cons.mp (hp.mem_iff.mp hv) with rfl|hu
    · exact le_rfl
    exact hM v hu
  obtain ⟨k,w,hr,hnw,hlw,hsw,hcost⟩ := hit hx hy hl hs hlen hbd hMy
  have hw' := (nn_cons.mp hnw).2
  have hy' := (nn_cons.mp (hy.perm hp)).2
  have hL' := (hlw.perm (.refl _) hp).tail
  have hwlen : w.length + 1 = x.length := hr.length_eq.symm
  have hylen : u.length + 1 = y.length := hp.length_eq.symm
  have hs' : w.sum = u.sum := by
    have hh := hsw.trans hp.sum_eq
    simpa only [sum_cons,add_right_inj] using hh
  obtain ⟨j,hj,hcost'⟩ := equal_chain hw' hy' hL' hs' (by omega) hM
  refine ⟨k+j,hr.trans ((hj.cons (hy M hMy)).perm_right hp.symm),?_⟩
  have hm := reserve_mono x (hU M hMy)
  unfold budget at *
  omega
termination_by x.length
decreasing_by omega

end Counted

open Counted

/-- In equal dimension and at equal mass, the bound is 0 for n ≤ 1,
1 for n = 2, and 2n − 4 for n ≥ 3. -/
theorem short_chain_equal_sum {x y : List ℝ} (hx : NN x) (hy : NN y) (hl : L x y)
    (hs : x.sum = y.sum) (hlen : x.length = y.length) :
    ∃ k : ℕ, MoveChain k x y ∧ k ≤ (x.length - 1) + (x.length - 3) := by
  by_cases hnil : y = []
  · subst y
    have hx0 : x = [] := eq_nil_of_length_eq_zero hlen
    subst x
    exact ⟨0,.zero hx (.refl _),Nat.zero_le _⟩
  obtain ⟨M,u,hp,hM⟩ := largest hnil
  have hMy : M ∈ y := hp.mem_iff.mpr mem_cons_self
  have hbd : ∀ v ∈ y, v ≤ M := by
    intro v hv
    rcases mem_cons.mp (hp.mem_iff.mp hv) with rfl|hu
    · exact le_rfl
    exact hM v hu
  obtain ⟨k,hk,hcost⟩ := equal_chain hx hy hl hs hlen hbd
  have hxne : x ≠ [] := length_pos_iff.mp (hlen.symm ▸ length_pos_iff.mpr hnil)
  have h := reserve_length_equal hx hl hs hxne hMy
  refine ⟨k,hk,?_⟩
  unfold budget at hcost
  omega

/-- In dimension n ≥ 2 at most 2n − 2 algebraic moves suffice.
In dimensions zero and one the bounds are respectively zero and one. -/
theorem short_chain_of_L {x y : List ℝ} (hx : NN x) (hy : NN y)
    (hl : L x y) (hlen : x.length = y.length) :
    ∃ k : ℕ, MoveChain k x y ∧ k ≤ max (min 1 x.length) (2*x.length - 2) := by
  by_cases hnil : y = []
  · subst y
    have hx0 : x = [] := eq_nil_of_length_eq_zero hlen
    subst x
    exact ⟨0,.zero hx (.refl _),Nat.zero_le _⟩
  have hn := length_pos_iff.mpr hnil
  by_cases hx1 : x.length = 1
  · obtain ⟨a,rfl⟩ := Counted.singleton_form hx1
    obtain ⟨b,rfl⟩ := Counted.singleton_form (hlen.symm.trans hx1)
    have hab : a ≤ b := by simpa using hl.sum_le hx hy
    have hstep : MoveChain 1 [a] [a+(b-a)] :=
      .single (.first (hx a mem_cons_self) (sub_nonneg.mpr hab)) (w := []) nn_nil
    rw [show a+(b-a) = b by ring] at hstep
    exact ⟨1,hstep,by simp⟩
  obtain ⟨M,u,hp,hM⟩ := largest hnil
  have hbd : ∀ v ∈ y, v ≤ M := by
    intro v hv
    rcases mem_cons.mp (hp.mem_iff.mp hv) with rfl|hu
    · exact le_rfl
    exact hM v hu
  obtain ⟨k,z,hr,hz,hL,hs,hcost⟩ := fill hx hy hl hbd (by omega)
  obtain ⟨j,hj,hcost'⟩ := equal_chain hz hy hL hs (hr.length_eq.symm.trans hlen) hbd
  have hzx := hr.length_eq
  exact ⟨k+j,hr.trans hj,by omega⟩

end KL

#print axioms KL.short_chain_equal_sum
#print axioms KL.short_chain_of_L
end

/- ======== 22   KLSquareBlocks ======== -/

/-!
# Square estimates along the two multiplicative moves
-/

noncomputable section
namespace KL.Square
open List Set
open Smooth (unitTime)
open scoped ContDiff

lemma third (M : ℝ) {a c d C : ℝ} {m : ℕ} (hm : 0 < m)
    (hd : 0 < d) (hda : d < a) (hac : a ≤ c) (hp : C*d^m = c*a^m) :
    Stable M (c :: replicate m a) (C :: replicate m d) := by
  let f : ℝ → ℝ := fun t => a-(a-d)*t
  let g : ℝ → ℝ := fun t => c*a^m/(f t)^m
  have h₀ : (0:ℝ) ∈ unitTime := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ unitTime := right_mem_Icc.mpr zero_le_one
  have ha := hd.trans hda
  have hc := ha.trans_le hac
  have hf₀ : f 0 = a := by simp [f]
  have hf₁ : f 1 = d := by simp [f]
  have hf : AntitoneOn f unitTime := fun _ _ _ _ h =>
    sub_le_sub_left (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hda.le)) _
  have hn (t : ℝ) (ht : t ∈ unitTime) : 0 < f t :=
    hd.trans_le (hf₁.symm.trans_le (hf ht h₁ ht.2))
  have df : ContDiffOn ℝ ∞ f unitTime :=
    contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)
  have dg : ContDiffOn ℝ ∞ g unitTime :=
    contDiffOn_const.div (df.pow m) (fun t ht => (pow_pos (hn t ht) m).ne')
  have hg : MonotoneOn g unitTime := by
    intro s hs t ht hst
    exact div_le_div_of_nonneg_left (mul_pos hc (pow_pos ha m)).le (pow_pos (hn t ht) _)
      (pow_le_pow_left₀ (hn t ht).le (hf hs ht hst) m)
  have he (t : ℝ) (ht : t ∈ unitTime) : g t * f t^m = c*a^m :=
    div_mul_cancel₀ _ (pow_pos (hn t ht) _).ne'
  have hg₀ : g 0 = c := by
    apply mul_right_cancel₀ (pow_pos ha m).ne'
    simpa only [hf₀] using he 0 h₀
  have hg₁ : g 1 = C := by
    apply mul_right_cancel₀ (pow_pos hd m).ne'
    simpa only [hf₁] using (he 1 h₁).trans hp.symm
  have hfg (t : ℝ) (ht : t ∈ unitTime) : f t ≤ g t :=
    (hf h₀ ht ht.1).trans (hf₀.trans_le (hac.trans (hg₀.symm.trans_le (hg h₀ ht ht.1))))

  let p (t : ℝ) := g t :: replicate m (f t)
  have pn (t : ℝ) (ht : t ∈ unitTime) : NN (p t) :=
    nn_cons.mpr ⟨(hn _ ht).le.trans (hfg _ ht), NN.repl (hn _ ht).le _⟩
  have pl (s t : ℝ) (hs : s ∈ unitTime) (ht : t ∈ unitTime) (hst : s ≤ t) : L (p s) (p t) :=
    arcL₃ (hn t ht) (hf hs ht hst) (hfg s hs) (hg hs ht hst) ((he t ht).trans (he s hs).symm)
  have cr : ContinuousOn (fun t => sqRank M (p t)) unitTime := by
    simp only [p,sqRank,sqSum,sum_cons,sum_replicate,map_cons,map_replicate,nsmul_eq_mul]
    have hfc := df.continuousOn
    have hgc := dg.continuousOn
    fun_prop
  have hh : Stable M (p 0) (p 1) := by
    apply of_curve p (K := 8) (by norm_num) cr pn
    intro hM s hs t ht hst
    have hmt : (p t).sum ≤ M := ((pl t 1 ht h₁ ht.2).sum_le (pn t ht) (pn 1 h₁)).trans hM
    obtain ⟨h₁',h₂'⟩ := sq_third hm (hn t ht) (hf hs ht hst) (hfg s hs) (hg hs ht hst)
      ((he t ht).trans (he s hs).symm) hmt
    refine ⟨pl s t hs ht hst,?_,.cons ?_ (.replicate h₁' m)⟩
    · dsimp only [p]
      linarith only [h₁',sq_nonneg (f s - f t)]
    · rw [sub_sq_comm]
      exact h₂'
  simpa only [p,hf₀,hf₁,hg₀,hg₁] using hh

lemma fourth (M : ℝ) {a b c d B C : ℝ} {m : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hda : d < a) (hab : a ≤ b) (hbc : b < c) (hbB : b ≤ B) (hBC : B ≤ C) (hCc : C ≤ c)
    (hsum : B+C+(m:ℝ)*d = b+c+(m:ℝ)*a) (hprod : B*C*d^m = b*c*a^m) :
    Stable M (b :: c :: replicate m a) (B :: C :: replicate m d) := by
  have h := root_arc hm hd hda hab hbc hbB hBC hCc hsum hprod
  obtain ⟨f,g,k,df,dg,dk,hf₀,hg₀,hk₀,hf₁,hg₁,hk₁,hf,hg,hk,he⟩ := h
  have h₀ : (0:ℝ) ∈ unitTime := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ unitTime := right_mem_Icc.mpr zero_le_one
  have hn (t : ℝ) (ht : t ∈ unitTime) : 0 < f t :=
    hd.trans_le (hf₁.symm.trans_le (hf ht h₁ ht.2))
  have hfg (t : ℝ) (ht : t ∈ unitTime) : f t ≤ g t :=
    (hf h₀ ht ht.1).trans (hf₀.trans_le (hab.trans (hg₀.symm.trans_le (hg h₀ ht ht.1))))
  have hgk (t : ℝ) (ht : t ∈ unitTime) : g t ≤ k t :=
    (hg ht h₁ ht.2).trans (hg₁.trans_le (hBC.trans (hk₁.symm.trans_le (hk ht h₁ ht.2))))

  have hca : a < C := by
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    linarith only [hsum,mul_lt_mul_of_pos_left hda hm',hBC,hab,hbc]
  have hc := (hd.trans hda).trans hca
  let K := 16*C/(C-a)
  have hK : 0 < K := div_pos (by positivity) (sub_pos.mpr hca)
  let p (t : ℝ) := g t :: k t :: replicate m (f t)
  have pn (t : ℝ) (ht : t ∈ unitTime) : NN (p t) := by
    have ng := (hn t ht).le.trans (hfg t ht)
    exact nn_cons.mpr ⟨ng,nn_cons.mpr ⟨ng.trans (hgk t ht),NN.repl (hn t ht).le _⟩⟩
  have cr : ContinuousOn (fun t => sqRank M (p t)) unitTime := by
    simp only [p,sqRank,sqSum,sum_cons,sum_replicate,map_cons,map_replicate,nsmul_eq_mul]
    have hfc := df.continuousOn
    have hgc := dg.continuousOn
    have hkc := dk.continuousOn
    fun_prop
  have hh : Stable M (p 0) (p 1) := by
    apply of_curve p hK.le cr pn
    intro _ s hs t ht hst
    have hs' := (he t ht).1.trans (he s hs).1.symm
    have hp' := (he t ht).2.trans (he s hs).2.symm
    have hl := arcL₄ (hn t ht) (hf hs ht hst) (hfg s hs) (hg hs ht hst) (hgk t ht)
        (hk hs ht hst) hs' hp'
    obtain ⟨h₁',h₂',h₃'⟩ := sq_fourth M hm (hn t ht) (hf hs ht hst) (hfg s hs)
      (hg hs ht hst) (hgk t ht) (hk hs ht hst) hs' hp' ((hf h₀ hs hs.1).trans_eq hf₀)
      hca (hk₁.symm.trans_le (hk hs h₁ hs.2))
    refine ⟨hl,?_,.cons ?_ (.cons h₃' (.replicate h₁' m))⟩
    · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h₁') hK)
    · rw [sub_sq_comm]
      exact h₂'
  simpa only [p,hg₀,hk₀,hf₀,hg₁,hk₁,hf₁] using hh

theorem rich (M : ℝ) : RichMoves (Stable M) where
  refl := Stable.refl M
  trans := Stable.trans
  perm := Stable.perm
  append := Stable.append
  first := first M
  second := second M
  third := fun hm hd hda hac _ hp => third M hm hd hda hac hp
  fourth := fourth M

theorem travel_of_L {x y : List ℝ} {M : ℝ} (hx : NN x) (hy : NN y)
    (h : L x y) (hlen : x.length = y.length) (hM : y.sum ≤ M) : Travel M x y := by
  obtain ⟨_,hm,_⟩ := short_chain_of_L hx hy h hlen
  have hp := hm.realize (rich M)
  simpa using hp [] nn_nil (by simpa using hM)

end KL.Square

#print axioms KL.Square.travel_of_L
end

/- ======== 23   KLPrinciple ======== -/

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

/- ======== 24   KLCompact ======== -/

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

/- ======== 25   KLImprove ======== -/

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

/- ======== 26   KLFactor ======== -/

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

/- ======== 27   KLMoves ======== -/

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

/- ======== 28   KLForward ======== -/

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

/- ======== 29   KLLimit ======== -/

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

/- ======== 30   KLReverse ======== -/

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

/- ======== 31   KLTheorem ======== -/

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

/- ======== 32   KLGeneration ======== -/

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

/- ======== 33   KLInfBasic ======== -/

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

/- ======== 34   KLInfReverse ======== -/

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

/- ======== 35   KLSeparation ======== -/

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

/- ======== 36   KLInterval ======== -/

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

/- ======== 37   KLBetween ======== -/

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

/- ======== 38   KLRank ======== -/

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

/- ======== 39   KLChain ======== -/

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

/- ======== 40   KLPath ======== -/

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

/- ======== 41   KLArea ======== -/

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

/- ======== 42   KLGap ======== -/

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

/- ======== 43   KLCubic ======== -/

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

/- ======== 44   KLHolder ======== -/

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

/- ======== 45   KLProductRank ======== -/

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

/- ======== 46   KLSquareParam ======== -/

/-!
# From the square estimate to affine-rank paths
-/

noncomputable section
namespace KL.Square
open List Set Filter Topology

variable {n : ℕ} {x y : Fin n → ℝ} {M K : ℝ}

lemma continuous_from_square {γ : ℝ → Fin n → ℝ} {f : ℝ → ℝ}
    (hc : Continuous f) (hm : Monotone f)
    (hb : ∀ s t, s ≤ t → ∀ i, (γ s i - γ t i)^2 ≤ K * (f t - f s)) :
    Continuous γ := by
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto (fun s => γ s i) (𝓝 t) (𝓝 (γ t i))
  rw [tendsto_iff_dist_tendsto_zero]
  have h (s : ℝ) : dist (γ s i) (γ t i) ≤ Real.sqrt (K * |f s - f t|) := by
    rw [Real.dist_eq]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    rcases le_total s t with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr (hm h)),neg_sub]
      exact hb s t h i
    · rw [abs_of_nonneg (sub_nonneg.mpr (hm h)),sub_sq_comm]
      exact hb t s h i
  apply squeeze_zero (fun _ => dist_nonneg) h
  have hs : Continuous (fun s => Real.sqrt (K * |f s - f t|)) :=
    (continuous_const.mul (hc.sub continuous_const).abs).sqrt
  simpa using hs.tendsto t

structure Segment (γ : ℝ → Fin n → ℝ) (x y : Fin n → ℝ) : Prop where
  cont : Continuous γ
  left : γ 0 = x
  right : γ 1 = y
  chamber : ∀ t, Antitone (γ t) ∧ ∀ i, 0 ≤ γ t i
  order : ∀ s t, s ≤ t → L (ofFn (γ s)) (ofFn (γ t))

def Good (γ : ℝ → Fin n → ℝ) (ρ : (Fin n → ℝ) → ℝ) (K : ℝ) : Prop :=
  Monotone (ρ ∘ γ) ∧
  ∀ s t, s ≤ t → ∀ i, (γ s i - γ t i)^2 ≤ K * (ρ (γ t) - ρ (γ s))

lemma Travel.segment (hs : Antitone x) (ht : Antitone y)
    (h : Travel M (ofFn x) (ofFn y)) :
    ∃ (γ : ℝ → Fin n → ℝ) (K : ℝ), 0 ≤ K ∧ Segment γ x y ∧ Good γ (quadRank M) K := by
  obtain ⟨K,p,hk,hc,_,_,hx,hy,hc',hstep⟩ := h
  have hv (t : ℝ) : ∃ a : Fin n → ℝ, ofFn a = p t := by
    have he : (p t).length = (p 0).length := by
      rcases le_total t 0 with h'|h'
      · exact (hstep _ _ h').dist.length_eq
      exact (hstep _ _ h').dist.length_eq.symm
    have hl : (p t).length = n := he.trans (hx.length_eq.symm.trans length_ofFn)
    rw [← hl]
    exact ⟨(p t).get,ofFn_get _⟩
  choose γ hγ using hv
  have hanti (t : ℝ) : Antitone (γ t) := by
    have hw : (ofFn (γ t)).Pairwise (· ≥ ·) := by rw [hγ]; exact (hc' t).1
    intro i j h
    rcases h.eq_or_lt with rfl|h'
    · exact le_rfl
    exact pairwise_ofFn.mp hw h'
  have hnn (t : ℝ) (i : Fin n) : 0 ≤ γ t i :=
    (hc' t).2 _ (by rw [← hγ]; exact mem_ofFn.mpr ⟨i,rfl⟩)
  have hr (t : ℝ) : quadRank M (γ t) = sqRank M (p t) := by rw [← hγ]; rfl
  have hf : Good γ (quadRank M) K := by
    constructor
    · intro s t hst
      simp only [Function.comp_apply,hr]
      exact (hstep _ _ hst).rank
    · intro s t hst i
      have h' := (hstep s t hst).dist
      rw [← hγ s, ← hγ t] at h'
      exact h'.ofFn i
  have hcγ : Continuous γ := by
    apply continuous_from_square _ hf.1 hf.2
    have he : quadRank M ∘ γ = fun t => sqRank M (p t) := funext hr
    rw [he]
    exact hc
  refine ⟨γ,K,hk,⟨hcγ,?_,?_,fun t => ⟨hanti t,hnn t⟩,?_⟩,hf⟩
  · exact Smooth.unique (hanti _) hs (by rw [hγ]; exact hx.symm)
  · exact Smooth.unique (hanti _) ht (by rw [hγ]; exact hy.symm)
  · intro s t hst
    rw [hγ,hγ]
    exact (hstep _ _ hst).rel

lemma Good.eq {γ : ℝ → Fin n → ℝ} {ρ : (Fin n → ℝ) → ℝ} (h : Good γ ρ K)
    {s t : ℝ} (he : ρ (γ s) = ρ (γ t)) : γ s = γ t := by
  have step {u v : ℝ} (huv : u ≤ v) (he' : ρ (γ u) = ρ (γ v)) : γ u = γ v := by
    funext i
    have e := h.2 u v huv i
    rw [he',sub_self,mul_zero] at e
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _)))
  rcases le_total s t with hst|hst
  · exact step hst he
  exact (step hst he.symm).symm

lemma Good.product {γ : ℝ → Fin n → ℝ} (h : Segment γ x y)
    (hK : 0 ≤ K) (hq : Good γ (quadRank M) K) :
    Good γ firstRank (K*max M (1/2)) := by
  constructor
  · intro s t hst
    by_cases he : γ s = γ t
    · simp only [Function.comp_apply,he,le_refl]
    exact (firstRank_lt (h.chamber s).2 (h.chamber t).2
      (h.chamber s).1 (h.chamber t).1 (h.order _ _ hst) he).le
  · intro s t hst i
    have hr := quadRank_le_firstRank M (h.chamber s).2 (h.chamber t).2 (h.order _ _ hst)
    rw [mul_assoc]
    exact (hq.2 _ _ hst i).trans (mul_le_mul_of_nonneg_left hr hK)

end KL.Square

#print axioms KL.Square.Travel.segment
end

/- ======== 47   KLSquareAffine ======== -/

/-!
# Half-Hölder interpolation for prescribed endpoints

The speed is set by an affine rank. The constant can depend on the two
endpoints. The bound is given after squaring both sides.
-/

noncomputable section
namespace KL
open List Set
namespace Square

variable {n : ℕ} {x y : Fin n → ℝ} {K : ℝ} {γ : ℝ → Fin n → ℝ}

lemma affine {ρ : (Fin n → ℝ) → ℝ} (hr : Continuous ρ) (hp : Segment γ x y)
    (hk : 0 ≤ K) (hg : Good γ ρ K) :
    ∃ (η : ℝ → Fin n → ℝ) (C : ℝ), 0 ≤ C ∧ Segment η x y ∧
      (∀ t ∈ Icc (0:ℝ) 1, ρ (η t) = ρ x + (ρ y - ρ x)*t) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∀ i, (η s i - η t i)^2 ≤ C*|s-t| := by
  have hxy : ρ x ≤ ρ y := by
    rw [← hp.left, ← hp.right]
    exact hg.1 zero_le_one
  have hd := sub_nonneg.mpr hxy
  let f (t : ℝ) := ρ x + (ρ y-ρ x) * max 0 (min 1 t)
  have hf : Continuous f := by unfold f; fun_prop
  have hm : Monotone f := fun _ _ h => add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min le_rfl h)) hd)
  have hI (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t = ρ x + (ρ y-ρ x)*t := by
    unfold f
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hv (t : ℝ) : ∃ u : ℝ, ρ (γ u) = f t := by
    have he : f t ∈ Icc ((ρ ∘ γ) 0) ((ρ ∘ γ) 1) := by
      simp only [Function.comp_apply,hp.left,hp.right]
      refine ⟨le_add_of_nonneg_right (mul_nonneg hd (le_max_left _ _)),?_⟩
      have h := mul_le_of_le_one_right hd
        (max_le (show (0:ℝ) ≤ 1 from zero_le_one) (min_le_left 1 t))
      unfold f
      linarith only [h]
    obtain ⟨u,_,hu⟩ := intermediate_value_Icc zero_le_one (hr.comp hp.cont).continuousOn he
    exact ⟨u,hu⟩
  choose q hq using hv
  let η := γ ∘ q
  have hmove (s t : ℝ) (hst : s ≤ t) :
      L (ofFn (η s)) (ofFn (η t)) ∧
      ∀ i, (η s i - η t i)^2 ≤ K*(f t - f s) := by
    rcases le_total (q s) (q t) with h|h
    · refine ⟨hp.order _ _ h,?_⟩
      intro i
      rw [← hq,← hq]
      exact hg.2 _ _ h _
    · have he : η s = η t := by
        apply hg.eq
        apply le_antisymm _ (hg.1 h)
        simp only [Function.comp_apply,hq]
        exact hm hst
      rw [he]
      exact ⟨fun _ _ => le_rfl,fun i => by simpa using mul_nonneg hk (sub_nonneg.mpr (hm hst))⟩
  refine ⟨η,K*(ρ y-ρ x),mul_nonneg hk hd,
    ⟨continuous_from_square hf hm (fun s t h => (hmove s t h).2),?_,?_,
    fun t => hp.chamber (q t),fun s t h => (hmove s t h).1⟩,?_,?_⟩
  · exact (hg.eq (s := q 0) (t := 0) (by rw [hq,hp.left]; simp [f])).trans hp.left
  · exact (hg.eq (s := q 1) (t := 1) (by rw [hq,hp.right]; simp [f])).trans hp.right
  · exact fun t ht => (hq t).trans (hI t ht)
  · have hordered (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t)
        (i : Fin n) : (η s i - η t i)^2 ≤ K*(ρ y-ρ x)*|s-t| := by
      apply ((hmove s t hst).2 i).trans_eq
      rw [hI _ hs,hI _ ht,abs_of_nonpos (sub_nonpos.mpr hst)]
      ring
    intro s hs t ht i
    rcases le_total s t with h|h
    · exact hordered s t hs ht h i
    rw [sub_sq_comm,abs_sub_comm]
    exact hordered t s ht hs h i

end Square

theorem half_holder_path {n : ℕ} {x y : Fin n → ℝ} {M : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : Antitone x) (ht : Antitone y) (hle : L (ofFn x) (ofFn y)) (hM : (ofFn y).sum ≤ M)
    (ρ : (Fin n → ℝ) → ℝ) (hρ : ρ = quadRank M ∨ ρ = firstRank) :
    ∃ (γ : ℝ → Fin n → ℝ) (C : ℝ), 0 ≤ C ∧ Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      (∀ t, Antitone (γ t) ∧ ∀ i, 0 ≤ γ t i) ∧
      (∀ s t : ℝ, s ≤ t → L (ofFn (γ s)) (ofFn (γ t))) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ρ (γ t) = ρ x + (ρ y - ρ x)*t) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∀ i, (γ s i - γ t i)^2 ≤ C*|s-t| := by
  obtain ⟨γ,K,hk,hp,hg⟩ := Square.Travel.segment hs ht
    (Square.travel_of_L (nn_vector hx) (nn_vector hy) hle (by simp) hM)
  have hc : Continuous ρ := by
    rcases hρ with rfl | rfl
    · exact continuous_quadRank _ _
    exact continuous_firstRank _
  obtain ⟨J,hj,he⟩ : ∃ J, 0 ≤ J ∧ Square.Good γ ρ J := by
    rcases hρ with rfl | rfl
    · exact ⟨_,hk,hg⟩
    exact ⟨_,mul_nonneg hk (le_max_of_le_right (by norm_num : (0:ℝ) ≤ 1/2)),hg.product hp hk⟩
  obtain ⟨η,C,hc',⟨hη,h₀,h₁,hn,hl⟩,ha,hb⟩ := Square.affine hc hp hj he
  exact ⟨η,C,hc',hη,h₀,h₁,hn,hl,ha,hb⟩

end KL

#check KL.half_holder_path
#print axioms KL.half_holder_path
end

/- ======== 48   KLSquareSharp ======== -/

/-!
# The square-root obstruction for every affine-rank path

From (2,0) to (1,1) the total mass cannot change along a monotone path.
Either affine rank then determines the squared distance to the last point.
No continuity hypothesis on the path is needed.
-/

noncomputable section
namespace KL
open List Set

private lemma tiny_square {β C : ℝ} (hβ : 1/2 < β) (hC : 0 < C) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ C*(e^2)^β < e := by
  let p := 2*β-1
  have hp : 0 < p := by unfold p; linarith
  have hq := Real.rpow_pos_of_pos (one_div_pos.mpr hC) (1/p)
  obtain ⟨e,he,he'⟩ := exists_between (lt_min zero_lt_one hq)
  refine ⟨e,he,(lt_min_iff.mp he').1,?_⟩
  have h := Real.rpow_lt_rpow he.le (lt_min_iff.mp he').2 hp
  rw [← Real.rpow_mul (one_div_pos.mpr hC).le,div_mul_cancel₀ _ hp.ne',Real.rpow_one] at h
  have h' : C*e^p < 1 := by
    simpa [hC.ne'] using mul_lt_mul_of_pos_left h hC
  unfold p at h'
  rw [Real.rpow_sub_one he.ne',← mul_div_assoc,div_lt_iff₀ he,one_mul] at h'
  rw [← Real.rpow_natCast_mul he.le]
  norm_num
  exact h'

private lemma two_coordinates (z : Fin 2 → ℝ) : ofFn z = [z 0,z 1] := by
  simp [ofFn_succ]

/-- The endpoint vectors are comparable in the logarithmic order. -/
lemma square_pair_comparable :
    L (ofFn (![2,0] : Fin 2 → ℝ)) (ofFn (![1,1] : Fin 2 → ℝ)) := by
  rw [two_coordinates,two_coordinates]
  change L [2,0] [1,1]
  refine barrier (a := 0) (M := 1) ?_ ?_ le_rfl ?_ ?_ ?_ ?_
  · norm_num [NN]
  · norm_num [NN]
  · simp
  · norm_num
  · exact fun _ ht ht' => False.elim (ht.not_ge ht')
  · exact at_most_one _ (by intro u hu _; simp at hu; exact hu.le)

/-- Both ranks give the same squared displacement law at every time. -/
theorem square_path_identity (M : ℝ) (ρ : (Fin 2 → ℝ) → ℝ)
    (hρ : ρ = quadRank M ∨ ρ = firstRank) (γ : ℝ → Fin 2 → ℝ)
    (h₀ : γ 0 = ![2,0]) (h₁ : γ 1 = ![1,1])
    (hn : ∀ t, ∀ i, 0 ≤ γ t i)
    (hmono : ∀ s t : ℝ, s ≤ t → L (ofFn (γ s)) (ofFn (γ t)))
    (haff : ∀ t ∈ Icc (0:ℝ) 1, ρ (γ t) = ρ (γ 0) + (ρ (γ 1) - ρ (γ 0))*t)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    (γ s 0 - 1)^2 = 1-s := by
  have hlo := (hmono 0 s hs.1).sum_le (nn_vector (hn 0)) (nn_vector (hn s))
  have hhi := (hmono s 1 hs.2).sum_le (nn_vector (hn s)) (nn_vector (hn 1))
  rw [h₀,two_coordinates,two_coordinates] at hlo
  rw [h₁,two_coordinates,two_coordinates] at hhi
  norm_num at hlo hhi
  have hsum : γ s 1 = 2-γ s 0 := by linarith only [hlo,hhi]
  have h := haff s hs
  rw [h₀,h₁] at h
  rcases hρ with rfl | rfl
  · have hq (z : Fin 2 → ℝ) :
        quadRank M z = M*(z 0+z 1) - ((z 0)^2+(z 1)^2)/4 := by
      rw [quadRank,two_coordinates]
      simp [sqSum]
    rw [hq,hq,hq,hsum] at h
    norm_num at h
    linarith only [h]
  · have hp (z : Fin 2 → ℝ) : firstRank z = (1+z 0)*(1+z 1) := by
      simp [firstRank,Fin.prod_univ_succ]
    rw [hp,hp,hp,hsum] at h
    norm_num at h
    linarith only [h]

/-- For these fixed endpoints every monotone affine-rank path fails
every Hölder estimate of exponent greater than one half, already when
comparing an interior time to the final time. -/
theorem square_path_sharp (M : ℝ) (_hM : 2 ≤ M) (ρ : (Fin 2 → ℝ) → ℝ)
    (hρ : ρ = quadRank M ∨ ρ = firstRank) :
    L (ofFn (![2,0] : Fin 2 → ℝ)) (ofFn (![1,1] : Fin 2 → ℝ)) ∧
    ∀ γ : ℝ → Fin 2 → ℝ, γ 0 = ![2,0] → γ 1 = ![1,1] →
      (∀ t, Antitone (γ t) ∧ ∀ i, 0 ≤ γ t i) →
      (∀ s t : ℝ, s ≤ t → L (ofFn (γ s)) (ofFn (γ t))) →
      (∀ t ∈ Icc (0:ℝ) 1, ρ (γ t) = ρ (γ 0) + (ρ (γ 1) - ρ (γ 0))*t) →
      ∀ β : ℝ, 1/2 < β → ∀ C : ℝ, 0 < C →
        ∃ s ∈ Ico (0:ℝ) 1, C*(1-s)^β < |γ s 0 - γ 1 0| := by
  refine ⟨square_pair_comparable,?_⟩
  intro γ h₀ h₁ hn hmono haff β hβ C hC
  obtain ⟨e,he,he',htiny⟩ := tiny_square hβ hC
  have hs : 1-e^2 ∈ Ico (0:ℝ) 1 := by constructor <;> nlinarith only [he,he']
  have hid := square_path_identity M ρ hρ γ h₀ h₁ (fun t => (hn t).2) hmono haff
    (1-e^2) ⟨hs.1,hs.2.le⟩
  have heq : 1-(1-e^2) = e^2 := by ring
  rw [heq] at hid
  have hdist : e ≤ |γ (1-e^2) 0 - 1| := by
    by_contra! h
    obtain ⟨hl,hu⟩ := abs_lt.mp h
    linarith only [hid,mul_pos (sub_pos.mpr hu) (sub_pos.mpr hl)]
  refine ⟨1-e^2,hs,?_⟩
  rw [h₁,heq]
  change C*(e^2)^β < |γ (1-e^2) 0 - 1|
  exact htiny.trans_le hdist

end KL

#print axioms KL.square_pair_comparable
#print axioms KL.square_path_identity
#print axioms KL.square_path_sharp
end

/- ======== 49   KLSingleSharpChain ======== -/

/-!
# Affine-rank paths through a prescribed chain

Restrict the order interval to points comparable with every marked point.
This is compact and still has strict interpolation. Every continuous path
in this restricted interval hits each marked rank, hence each marked point.
-/

noncomputable section
namespace KL.SingleSharp
open Set List

variable {n : ℕ} {x y : Fin n → ℝ}

abbrev rel (a b : Fin n → ℝ) := L (ofFn a) (ofFn b)

lemma rfl_rel (a : Fin n → ℝ) : rel a a := fun _ _ => le_rfl

lemma trans {a b c : Fin n → ℝ} (h : rel a b) (k : rel b c) : rel a c :=
  fun t ht => (h t ht).trans (k t ht)

-- These local interval arguments follow the proofs in KLPath.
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


/-- Every prescribed chain in a Klemeš interval lies in the image of
a continuous monotone path with the chosen affine rank. -/
theorem through_chain (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxs : Antitone x) (hys : Antitone y) (hle : rel x y)
    (T : Set (Fin n → ℝ)) (hT : T ⊆ pathInterval x y)
    (hchain : ∀ a ∈ T, ∀ b ∈ T, rel a b ∨ rel b a)
    (ρ : (Fin n → ℝ) → ℝ) (hc : Continuous ρ)
    (hs : ∀ a ∈ pathInterval x y, ∀ b ∈ pathInterval x y,
      rel a b → a ≠ b → ρ a < ρ b) :
    ∃ γ : ℝ → Fin n → ℝ, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      (∀ t, γ t ∈ pathInterval x y) ∧
      (∀ s t : ℝ, s ≤ t → rel (γ s) (γ t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ρ (γ t) = ρ x + (ρ y - ρ x) * t) ∧
      ∀ z ∈ T, ∃ t ∈ Icc (0 : ℝ) 1, γ t = z := by
  let K := pathInterval x y ∩ {a | ∀ b ∈ T, rel a b ∨ rel b a}
  have hclosed (b : Fin n → ℝ) : IsClosed {a | rel a b ∨ rel b a} := by
    rw [Set.setOf_or]
    exact (closedLleft b).union (closedLright b)
  have hK : IsCompact K := (compact_pathInterval x hy).inter_right
    (closed_forall fun b => closed_forall fun _ => hclosed b)
  have hTK : T ⊆ K := fun z hz => ⟨hT hz,hchain z hz⟩
  have hxK : x ∈ K :=
    ⟨⟨hx,hxs,rfl_rel _,hle⟩,fun _ hb => Or.inl (hT hb).2.2.1⟩
  have hyK : y ∈ K :=
    ⟨⟨hy,hys,hle,rfl_rel _⟩,fun _ hb => Or.inr (hT hb).2.2.2⟩
  have hbetween (a : Fin n → ℝ) (ha : a ∈ K) (b : Fin n → ℝ) (hb : b ∈ K)
      (hab : rel a b) (hne : a ≠ b) :
      ∃ c ∈ K, rel a c ∧ rel c b ∧ a ≠ c ∧ c ≠ b := by
    by_cases hm : ∃ c ∈ T, rel a c ∧ rel c b ∧ a ≠ c ∧ c ≠ b
    · obtain ⟨c,hcT,h⟩ := hm
      exact ⟨c,hTK hcT,h⟩
    obtain ⟨c,hcI,hac,hcb,hac',hcb'⟩ := path_between a ha.1 b hb.1 hab hne
    refine ⟨c,⟨hcI,?_⟩,hac,hcb,hac',hcb'⟩
    intro z hz
    by_cases hza : rel z a
    · exact Or.inr (trans hza hac)
    by_cases hbz : rel b z
    · exact Or.inl (trans hcb hbz)
    have haz := (ha.2 z hz).resolve_right hza
    have hzb := (hb.2 z hz).resolve_left hbz
    exact False.elim (hm ⟨z,hz,haz,hzb,
      by rintro rfl; exact hza (rfl_rel _),
      by rintro rfl; exact hbz (rfl_rel _)⟩)
  obtain ⟨γ,hγ,h0,h1,hmem,hmono,haff⟩ :=
    compact_rank_path hK rel rfl_rel (fun h g => trans h g) hclosed ρ hc
      (fun a ha b hb => hs a ha.1 b hb.1)
      hbetween hxK hyK (fun a ha => ha.1.2.2)
  refine ⟨γ,hγ,h0,h1,fun t => (hmem t).1,hmono,haff,?_⟩
  intro z hz
  have hweaken (a : Fin n → ℝ) (ha : a ∈ K) (b : Fin n → ℝ) (hb : b ∈ K)
      (hab : rel a b) : ρ a ≤ ρ b := by
    by_cases he : a = b
    · rw [he]
    exact (hs a ha.1 b hb.1 hab he).le
  have hlevel : ρ z ∈ Icc ((ρ ∘ γ) 0) ((ρ ∘ γ) 1) := by
    simp only [Function.comp_apply,h0,h1]
    exact ⟨hweaken x hxK z (hTK hz) (hT hz).2.2.1,
      hweaken z (hTK hz) y hyK (hT hz).2.2.2⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one
    (hc.comp hγ).continuousOn hlevel
  change ρ (γ t) = ρ z at he
  refine ⟨t,ht,?_⟩
  by_contra hn
  rcases (hmem t).2 z hz with h | h
  · exact he.not_lt (hs _ (hmem t).1 z (hT hz) h hn)
  · exact he.symm.not_lt (hs z (hT hz) _ (hmem t).1 h (Ne.symm hn))

end KL.SingleSharp

#print axioms KL.SingleSharp.through_chain
end

/- ======== 50   KLCells ======== -/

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

/- ======== 51   KLFinite ======== -/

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

/- ======== 52   KLProbTriple ======== -/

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

/- ======== 53   KLSingleSharpTriples ======== -/

/-!
# A prescribed chain of triples approaching the uniform point

For each e = (1/2)^j / 8 the two consecutive marked vectors have a
coordinate gap of order e and rank gaps of order e^3. The next marked
pair starts above the preceding one in the logarithmic order.
-/

noncomputable section
namespace KL.SingleSharp
open List Set

abbrev Triple := Fin 3 → ℝ

def step (j : ℕ) : ℝ := (1/2 : ℝ)^j / 8

def left (j : ℕ) : Triple :=
  let e := step j
  ![1+3*e,1-e,1-2*e]

def right (j : ℕ) : Triple :=
  let e := step j
  let u := e-e^2
  ![1+2*u,1+u,1-3*u]

def top : Triple := fun _ => 1

lemma step_pos (j : ℕ) : 0 < step j := by unfold step; positivity

lemma step_next (j : ℕ) : step (j+1) = step j / 2 := by
  unfold step
  rw [pow_succ]
  ring

lemma step_lt (j : ℕ) : step j < 1/4 := by
  induction j with
  | zero => norm_num [step]
  | succ j ih => rw [step_next]; linarith

-- The local calculations are the explicit version of KLHolderSharp's
-- triple construction. We keep the two vectors as named functions here.
lemma pair_data (j : ℕ) :
    StrictAnti (left j) ∧ StrictAnti (right j) ∧
    (∀ i, 0 < left j i ∧ 0 < right j i ∧
      |left j i - 1| ≤ 3*step j ∧ |right j i - 1| ≤ 3*step j) ∧
    (ofFn (left j)).sum = 3 ∧ (ofFn (right j)).sum = 3 ∧ rel (left j) (right j) ∧
    step j ≤ |left j 0 - right j 0| ∧
    quadRank 3 (right j) - quadRank 3 (left j) ∈ Ioc 0 (28*(step j)^3) ∧
    firstRank (right j) - firstRank (left j) ∈ Ioc 0 (28*(step j)^3) := by
  let e := step j
  have he : 0 < e := step_pos j
  have he4 : e < 1/4 := step_lt j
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
  refine ⟨hxs,hys,hclose,?_,?_,hl,hgap,?_,?_⟩
  · change (ofFn x).sum = 3
    rw [hx]; simp; ring
  · change (ofFn y).sum = 3
    rw [hy]; simp; ring
  · change quadRank 3 y - quadRank 3 x ∈ Ioc 0 (28*e^3)
    have hr : quadRank 3 y - quadRank 3 x = 7/2*(e^2-u^2) := by
      unfold quadRank
      rw [hx,hy]
      simp [sqSum]
      ring
    rw [hr]
    constructor
    · linarith only [hlt2]
    · rw [hdiff]
      linarith only [show 0 < e^3 by positivity,show 0 < e^4 by positivity]
  · change firstRank y - firstRank x ∈ Ioc 0 (28*e^3)
    have hr : firstRank y - firstRank x = 14*(e^2-u^2)-6*e^3-6*u^3 := by
      simp [firstRank,Fin.prod_univ_succ,x,y]
      ring
    rw [hr]
    constructor
    · linarith only [hprod,hlt2]
    · rw [hdiff]
      linarith only [show 0 < e^3 by positivity,show 0 < u^3 by positivity,
        show 0 < e^4 by positivity]


lemma pair_le (j : ℕ) : rel (left j) (right j) := (pair_data j).2.2.2.2.2.1

lemma right_le_next (j : ℕ) : rel (right j) (left (j+1)) := by
  let e := step j
  let u := e-e^2
  have he : 0 < e := step_pos j
  have he4 : e < 1/4 := step_lt j
  have hu : 3*e/4 ≤ u := by unfold u; nlinarith
  have hue : u < e := by unfold u; nlinarith
  have hl : ofFn (left (j+1)) = [1+3*(e/2),1-e/2,1-2*(e/2)] := by
    simp [left,e,step_next,ofFn_succ]
  have hr : ofFn (right j) = [1+2*u,1+u,1-3*u] := by
    simp [right,e,u,ofFn_succ]
  unfold rel
  rw [hr,hl]
  apply (L_triple_same_sum (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by ring)).mpr
  have hp : 0 < u := by linarith
  have h2 : (e/2)^2 ≤ u^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine ⟨by linarith,?_⟩
  linarith only [h2,show 0 < u^3 by positivity,show 0 < e^3 by positivity]

lemma right_le_top (j : ℕ) : rel (right j) top := by
  let e := step j
  let u := e-e^2
  have he : 0 < e := step_pos j
  have he4 : e < 1/4 := step_lt j
  have hp : 0 < u := by unfold u; nlinarith
  have hue : u < e := by unfold u; nlinarith
  have hr : ofFn (right j) = [1+2*u,1+u,1-3*u] := by
    simp [right,e,u,ofFn_succ]
  have ht : ofFn top = [1,1,1] := by simp [top,ofFn_succ]
  unfold rel
  rw [hr,ht]
  apply (L_triple_same_sum (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by ring)).mpr
  refine ⟨by linarith,?_⟩
  linarith only [show 0 < u^2 by positivity,show 0 < u^3 by positivity]

lemma left_le_left {j k : ℕ} (h : j ≤ k) : rel (left j) (left k) := by
  induction k, h using Nat.le_induction with
  | base => exact rfl_rel _
  | succ k _ ih => exact trans ih (trans (pair_le k) (right_le_next k))

lemma top_nonneg (i : Fin 3) : 0 ≤ top i := zero_le_one

lemma top_sum : (ofFn top).sum = 3 := by norm_num [top,ofFn_succ]

lemma left_nonneg (j : ℕ) (i : Fin 3) : 0 ≤ left j i :=
  ((pair_data j).2.2.1 i).1.le

lemma left_anti (j : ℕ) : Antitone (left j) := (pair_data j).1.antitone

lemma left_le_top (j : ℕ) : rel (left j) top := trans (pair_le j) (right_le_top j)

def marks : Set Triple := {z | ∃ j, z = left j ∨ z = right j}

lemma marks_sub : marks ⊆ pathInterval (left 0) top := by
  rintro z ⟨j, rfl|rfl⟩
  · exact ⟨left_nonneg j,left_anti j,left_le_left (Nat.zero_le j),left_le_top j⟩
  · exact ⟨fun i => ((pair_data j).2.2.1 i).2.1.le,(pair_data j).2.1.antitone,
      trans (left_le_left (Nat.zero_le j)) (pair_le j),right_le_top j⟩

private lemma block_order {j k : ℕ} (hlt : j < k) (x y : Triple)
    (hx : x = left j ∨ x = right j) (hy : y = left k ∨ y = right k) :
    rel x y := by
  have hx' : rel x (right j) := by
    rcases hx with rfl|rfl
    · exact pair_le j
    · exact rfl_rel _
  have hy' : rel (left k) y := by
    rcases hy with rfl|rfl
    · exact rfl_rel _
    · exact pair_le k
  exact trans hx' (trans (right_le_next j) (trans (left_le_left hlt) hy'))

lemma marks_chain : ∀ a ∈ marks, ∀ b ∈ marks, rel a b ∨ rel b a := by
  rintro a ⟨j,hj⟩ b ⟨k,hk⟩
  rcases lt_trichotomy j k with h|rfl|h
  · exact Or.inl (block_order h a b hj hk)
  · rcases hj with rfl|rfl <;> rcases hk with rfl|rfl
    · exact Or.inl (rfl_rel _)
    · exact Or.inl (pair_le _)
    · exact Or.inr (pair_le _)
    · exact Or.inl (rfl_rel _)
  · exact Or.inr (block_order h b a hk hj)

end KL.SingleSharp

#print axioms KL.SingleSharp.pair_data
#print axioms KL.SingleSharp.marks_chain
end

/- ======== 54   KLSingleSharp ======== -/

/-!
# The one-third obstruction on a single path for each rank

Both paths join the same two triples of sum three. For each choice
of rank the path is chosen before the candidate exponent and constant.
No claim of failure on every connecting path is made.
-/

noncomputable section
namespace KL
open List Set
namespace SingleSharp

private lemma tiny_step {β C : ℝ} (hβ : 1/3 < β) (hC : 0 < C) :
    ∃ j : ℕ, C*(28*(step j)^3)^β < step j := by
  let p := 3*β-1
  let B := C*28^β
  have hp : 0 < p := by unfold p; linarith
  have hB : 0 < B := mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)
  have hq := Real.rpow_pos_of_pos (one_div_pos.mpr hB) (1/p)
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (show 0 < 8*((1/B)^(1/p)) by
    exact mul_pos (by norm_num) hq) (by norm_num : (1:ℝ)/2 < 1)
  let e := step j
  have he : 0 < e := step_pos j
  have he' : e < (1/B)^(1/p) := by unfold e step; linarith only [hj]
  refine ⟨j,?_⟩
  change C*(28*e^3)^β < e
  have h := Real.rpow_lt_rpow he.le he' hp
  rw [← Real.rpow_mul (one_div_pos.mpr hB).le,div_mul_cancel₀ _ hp.ne', Real.rpow_one] at h
  have h' : B * (e^p) < 1 := by
    simpa [hB.ne'] using mul_lt_mul_of_pos_left h hB
  unfold B p at h'
  rw [Real.rpow_sub_one he.ne',← mul_div_assoc,div_lt_iff₀ he,one_mul] at h'
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 28) (by positivity),← mul_assoc,
    ← Real.rpow_natCast_mul he.le]
  norm_num
  exact h'


private lemma start_eq : left 0 = ![11/8,7/8,3/4] := by
  rw [funext_iff]
  norm_num [Fin.forall_fin_succ,left,step]

theorem sharp_for (ρ : Triple → ℝ) (hc : Continuous ρ)
    (hs : ∀ a ∈ pathInterval (left 0) top, ∀ b ∈ pathInterval (left 0) top,
      rel a b → a ≠ b → ρ a < ρ b)
    (hpair : ∀ j, ρ (right j) - ρ (left j) ∈ Ioc 0 (28*(step j)^3)) :
    ∃ γ : ℝ → Fin 3 → ℝ, Continuous γ ∧
      γ 0 = ![11/8,7/8,3/4] ∧ γ 1 = (fun _ => 1) ∧
      (∀ t, Antitone (γ t) ∧ (∀ i, 0 ≤ γ t i) ∧ (ofFn (γ t)).sum = 3) ∧
      (∀ s t : ℝ, s ≤ t → L (ofFn (γ s)) (ofFn (γ t))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ρ (γ t) = ρ (γ 0) + (ρ (γ 1) - ρ (γ 0)) * t) ∧
      ∀ β : ℝ, 1/3 < β → ∀ C : ℝ, 0 < C →
        ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, s < t ∧
          ∃ i : Fin 3, C * (t - s)^β < |γ s i - γ t i| := by
  have ha : Antitone top := fun _ _ _ => le_rfl
  obtain ⟨γ,hγ,h0,h1,hmem,hmono,haff,hmark⟩ :=
    through_chain (left_nonneg 0) top_nonneg (left_anti 0) ha (left_le_top 0)
      marks marks_sub marks_chain ρ hc hs
  have hne : left 0 ≠ top := by
    intro he
    have he' := congrFun he 0
    change 1 + 3 * step 0 = 1 at he'
    norm_num [step] at he'
  let d := ρ top - ρ (left 0)
  have h0m := hmem 0
  have h1m := hmem 1
  rw [h0] at h0m
  rw [h1] at h1m
  have hd : 0 < d := sub_pos.mpr (hs _ h0m _ h1m (left_le_top 0) hne)
  refine ⟨γ,hγ,h0.trans start_eq,h1,?_,hmono,?_,?_⟩
  · intro t
    obtain ⟨hn,hs',ha',hb'⟩ := hmem t
    have hu := hb'.sum_le (nn_vector hn) (nn_vector top_nonneg)
    have hl := ha'.sum_le (nn_vector (left_nonneg 0)) (nn_vector hn)
    rw [top_sum] at hu
    rw [(pair_data 0).2.2.2.1] at hl
    exact ⟨hs',hn,le_antisymm hu hl⟩
  · intro t ht
    rw [h0,h1]
    exact haff t ht
  intro β hβ C hC
  have hdb := Real.rpow_pos_of_pos hd β
  have hC' := div_pos hC hdb
  obtain ⟨j,hj⟩ := tiny_step hβ hC'
  obtain ⟨s,hs',he⟩ := hmark (left j) ⟨j,Or.inl rfl⟩
  obtain ⟨t,ht,hf⟩ := hmark (right j) ⟨j,Or.inr rfl⟩
  have hs0 := haff s hs'
  have ht0 := haff t ht
  rw [he] at hs0
  rw [hf] at ht0
  have hr : ρ (right j) - ρ (left j) = d * (t-s) := by
    rw [hs0,ht0]
    unfold d
    ring
  obtain ⟨hpos,hbound⟩ := hpair j
  have hst : s < t := by
    by_contra! h
    rw [hr] at hpos
    exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr h))
  refine ⟨s,hs',t,ht,hst,0,?_⟩
  rw [he,hf]
  calc
    C*(t-s)^β = (C/d^β)*(ρ (right j)-ρ (left j))^β := by
      rw [hr,Real.mul_rpow hd.le (sub_nonneg.mpr hst.le)]
      rw [← mul_assoc,div_mul_cancel₀ _ hdb.ne']
    _ ≤ (C/d^β)*(28*(step j)^3)^β := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hpos.le hbound (by linarith)) hC'.le
    _ < step j := hj
    _ ≤ _ := (pair_data j).2.2.2.2.2.2.1

lemma bound {z : Triple} (hz : z ∈ pathInterval (left 0) top) (i : Fin 3) : z i ≤ 3 := by
  have hn := nn_vector hz.1
  have h := hz.2.2.2.sum_le hn (nn_vector top_nonneg)
  rw [top_sum] at h
  exact (List.single_le_sum hn _ (mem_ofFn.mpr ⟨i,rfl⟩)).trans h

end SingleSharp
open SingleSharp

/-- One affine quadratic-rank path fails every Hölder estimate
with exponent greater than one third. -/
theorem single_path_sharp_quadRank :
    ∃ γ : ℝ → Fin 3 → ℝ, Continuous γ ∧
      γ 0 = ![11/8,7/8,3/4] ∧ γ 1 = (fun _ => 1) ∧
      (∀ t, Antitone (γ t) ∧ (∀ i, 0 ≤ γ t i) ∧ (ofFn (γ t)).sum = 3) ∧
      (∀ s t : ℝ, s ≤ t → L (ofFn (γ s)) (ofFn (γ t))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        quadRank 3 (γ t) = quadRank 3 (γ 0) + (quadRank 3 (γ 1) - quadRank 3 (γ 0)) * t) ∧
      ∀ β : ℝ, 1/3 < β → ∀ C : ℝ, 0 < C →
        ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, s < t ∧
          ∃ i : Fin 3, C * (t - s)^β < |γ s i - γ t i| :=
  sharp_for (quadRank 3) (continuous_quadRank 3 3)
    (fun _ ha _ hb h => quadRank_lt ha.1 hb.1 ha.2.1 hb.2.1 h (bound ha) (bound hb))
    (fun j => (pair_data j).2.2.2.2.2.2.2.1)

/-- One affine product-rank path fails every Hölder estimate
with exponent greater than one third. -/
theorem single_path_sharp_firstRank :
    ∃ γ : ℝ → Fin 3 → ℝ, Continuous γ ∧
      γ 0 = ![11/8,7/8,3/4] ∧ γ 1 = (fun _ => 1) ∧
      (∀ t, Antitone (γ t) ∧ (∀ i, 0 ≤ γ t i) ∧ (ofFn (γ t)).sum = 3) ∧
      (∀ s t : ℝ, s ≤ t → L (ofFn (γ s)) (ofFn (γ t))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        firstRank (γ t) = firstRank (γ 0) + (firstRank (γ 1) - firstRank (γ 0)) * t) ∧
      ∀ β : ℝ, 1/3 < β → ∀ C : ℝ, 0 < C →
        ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, s < t ∧
          ∃ i : Fin 3, C * (t - s)^β < |γ s i - γ t i| :=
  sharp_for firstRank (continuous_firstRank 3)
    (fun _ ha _ hb => firstRank_lt ha.1 hb.1 ha.2.1 hb.2.1)
    (fun j => (pair_data j).2.2.2.2.2.2.2.2)

end KL

#print axioms KL.single_path_sharp_quadRank
#print axioms KL.single_path_sharp_firstRank
end
