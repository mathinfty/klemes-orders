/-
Finite generation and smooth paths for the Klemes order. Lean 4.24.0 / Mathlib v4.24.0.
Self-contained project source. No project .olean files are imported.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.List.Sort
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

/- ======== 03   KLRichBasic ======== -/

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

/- ======== 04   KLSmoothTrace ======== -/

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

/- ======== 05   KLSmoothSort ======== -/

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

/- ======== 06   KLSmoothSplit ======== -/

/-!
# Refinement at crossings with constant coordinates
-/

noncomputable section
namespace KL.Smooth
open Set List
open scoped ContDiff

def Directed (f : Curve) := MonotoneOn f unitTime ∨ AntitoneOn f unitTime

def Split (f g : Curve) : Prop :=
  ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
    ∃ m ∈ Icc a b, Comparable f g a m ∧ Comparable f g m b

lemma Comparable.mono {f g : Curve} {a b u v : ℝ}
    (h : Comparable f g a b) (hu : a ≤ u) (hv : v ≤ b) : Comparable f g u v := by
  have hi := Icc_subset_Icc hu hv
  exact h.imp (fun H t ht => H t (hi ht)) (fun H t ht => H t (hi ht))

lemma Comparable.symm {f g : Curve} {a b : ℝ}
    (h : Comparable f g a b) : Comparable g f a b := Or.symm h

lemma Comparable.split {f g : Curve} (h : Comparable f g 0 1) : Split f g :=
  fun a _b ha hab hb =>
    ⟨a, left_mem_Icc.mpr hab, h.mono ha (hab.trans hb), h.mono ha hb⟩

lemma Split.symm {f g : Curve} (h : Split f g) : Split g f := by
  intro a b ha hab hb
  obtain ⟨m, hm, hp, hq⟩ := h a b ha hab hb
  exact ⟨m, hm, hp.symm, hq.symm⟩

lemma split_const {f : Curve} (hf : ContinuousOn f unitTime) (hm : Directed f) (c : ℝ) :
    Split f (fun _ => c) := by
  intro a b ha hab hb
  have hi : Icc a b ⊆ unitTime := Icc_subset_Icc ha hb
  have hl : a ∈ unitTime := hi (left_mem_Icc.mpr hab)
  have hr : b ∈ unitTime := hi (right_mem_Icc.mpr hab)
  have all (h : Comparable f (fun _ => c) a b) :
      ∃ m ∈ Icc a b, Comparable f (fun _ => c) a m ∧ Comparable f (fun _ => c) m b :=
    ⟨a, left_mem_Icc.mpr hab, h.mono le_rfl hab, h⟩
  rcases hm with h|h
  · by_cases hc : c ≤ f a
    · exact all (.inr (fun t ht => hc.trans (h hl (hi ht) ht.1)))
    by_cases hd : f b ≤ c
    · exact all (.inl (fun t ht => (h (hi ht) hr ht.2).trans hd))
    obtain ⟨m, hmem, he⟩ := intermediate_value_Icc hab (hf.mono hi)
      (show c ∈ Icc (f a) (f b) from ⟨le_of_not_ge hc, le_of_not_ge hd⟩)
    refine ⟨m,hmem,.inl (fun t ht => ?_),.inr (fun t ht => ?_)⟩
    · exact (h (hi ⟨ht.1,ht.2.trans hmem.2⟩) (hi hmem) ht.2).trans_eq he
    · exact he.symm.trans_le (h (hi hmem) (hi ⟨hmem.1.trans ht.1,ht.2⟩) ht.1)
  · by_cases hc : c ≤ f b
    · exact all (.inr (fun t ht => hc.trans (h (hi ht) hr ht.2)))
    by_cases hd : f a ≤ c
    · exact all (.inl (fun t ht => (h hl (hi ht) ht.1).trans hd))
    obtain ⟨m, hmem, he⟩ := intermediate_value_Icc' hab (hf.mono hi)
      (show c ∈ Icc (f b) (f a) from ⟨le_of_not_ge hc, le_of_not_ge hd⟩)
    refine ⟨m,hmem,.inr (fun t ht => ?_),.inl (fun t ht => ?_)⟩
    · exact he.symm.trans_le (h (hi ⟨ht.1,ht.2.trans hmem.2⟩) (hi hmem) ht.2)
    · exact (h (hi hmem) (hi ⟨hmem.1.trans ht.1,ht.2⟩) ht.1).trans_eq he

lemma refine_pairs {l : List Curve} (p : List (Curve × Curve))
    (hs : ∀ q ∈ p, Split q.1 q.2) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (finish : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      (∀ q ∈ p, Comparable q.1 q.2 u v) → Path (values l u) (values l v)) :
    Path (values l a) (values l b) := by
  induction p generalizing a b with
  | nil => exact finish a b le_rfl hab le_rfl (by simp)
  | cons q p ih =>
    obtain ⟨m,hm,hl,hr⟩ := hs q (by simp) a b ha hab hb
    have hs' : ∀ r ∈ p, Split r.1 r.2 := fun r h => hs _ (mem_cons_of_mem _ h)
    apply Path.trans (y := values l m)
    · apply ih hs' ha hm.1 (hm.2.trans hb)
      intro u v hu huv hv hc
      apply finish u v hu huv (hv.trans hm.2)
      intro r h
      rcases mem_cons.mp h with rfl|h
      · exact hl.mono hu hv
      exact hc r h
    · apply ih hs' (ha.trans hm.1) hm.2 hb
      intro u v hu huv hv hc
      apply finish u v (hm.1.trans hu) huv hv
      intro r h
      rcases mem_cons.mp h with rfl|h
      · exact hr.mono hu hv
      exact hc r h

lemma Arc.path {l : List Curve} (hl : Arc l) (h : ∀ f ∈ l, ∀ g ∈ l, Split f g) :
    Path (values l 0) (values l 1) := by
  apply refine_pairs (l.product l) _ le_rfl zero_le_one le_rfl
  · intro a b ha hab hb hc
    exact hl.segment ha hab hb (fun f hf g hg => hc (f,g) (mem_product.mpr ⟨hf,hg⟩))
  · intro q hq
    obtain ⟨hf,hg⟩ := mem_product.mp hq
    exact h _ hf _ hg

def constant (x _t : ℝ) := x

@[simp] lemma values_append (l : List Curve) (w : List ℝ) (t : ℝ) :
    values (l ++ w.map constant) t = values l t ++ w := by
  simp [values, Function.comp_def, constant]

lemma Arc.extend {l : List Curve} (hl : Arc l) {w : List ℝ} (hw : NN w) :
    Arc (l ++ w.map constant) where
  smooth := by
    intro f hf
    rcases mem_append.mp hf with h|h
    · exact hl.smooth f h
    obtain ⟨x,_,rfl⟩ := mem_map.mp h
    exact contDiffOn_const
  nn := by
    intro t ht
    rw [values_append]
    exact nn_append.mpr ⟨hl.nn t ht,hw⟩
  order := by
    intro s hs t ht hst u hu
    rw [values_append, values_append, psi_append, psi_append]
    exact add_le_add (hl.order s hs t ht hst u hu) le_rfl

lemma Arc.stable {l : List Curve} (hl : Arc l)
    (hm : ∀ f ∈ l, Directed f) (hc : ∀ f ∈ l, ∀ g ∈ l, Comparable f g 0 1) :
    Stable (values l 0) (values l 1) := by
  intro w hw
  rw [← values_append, ← values_append]
  apply (hl.extend hw).path
  intro f hf g hg
  rcases mem_append.mp hf with hf|hf <;> rcases mem_append.mp hg with hg|hg
  · exact (hc f hf g hg).split
  · obtain ⟨c,_,rfl⟩ := mem_map.mp hg
    exact split_const (hl.smooth f hf).continuousOn (hm f hf) c
  · obtain ⟨c,_,rfl⟩ := mem_map.mp hf
    exact (split_const (hl.smooth g hg).continuousOn (hm g hg) c).symm
  · obtain ⟨c,_,rfl⟩ := mem_map.mp hf
    obtain ⟨d,_,rfl⟩ := mem_map.mp hg
    apply Comparable.split
    exact (le_total c d).imp (fun h _ _ => h) (fun h _ _ => h)

lemma Stable.refl {x : List ℝ} (hx : NN x) : Stable x x := by
  have ha : Arc [] := ⟨by simp, by simp [values], fun _ _ _ _ _ _ _ => le_rfl⟩
  have he := ha.stable (by simp) (by simp)
  simpa [values] using he.append hx

end KL.Smooth

#print axioms KL.Smooth.Arc.stable
end

/- ======== 07   KLBarrier ======== -/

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

/- ======== 08   KLGeometry ======== -/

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

/- ======== 09   KLArcL ======== -/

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

/- ======== 10   KLRootArcAlgebra ======== -/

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

/- ======== 11   KLRootArc ======== -/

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

/- ======== 12   KLSmoothMoves ======== -/

/-!
# Realization of the algebraic moves by smooth sorted arcs
-/

noncomputable section
namespace KL.Smooth
open List Set
open scoped ContDiff

lemma Comparable.refl (f : Curve) : Comparable f f 0 1 := Or.inl (fun _ _ => le_rfl)

lemma stable_one {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) : Stable [c] [c+δ] := by
  let f : Curve := fun t => c + δ*t
  have hf : MonotoneOn f unitTime :=
    fun _ _ _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_left h hδ)
  have hn (t : ℝ) (ht : t ∈ unitTime) : 0 ≤ f t := add_nonneg hc (mul_nonneg hδ ht.1)
  have ha : Arc [f] := by
    constructor
    · intro p hp
      obtain rfl := mem_singleton.mp hp
      exact contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)
    · intro t ht
      simp [values, hn t ht]
    · intro s hs t ht hst
      have h := arcL₁ (hn _ hs) (sub_nonneg.mpr (hf hs ht hst))
      rw [add_sub_cancel] at h
      exact h
  have hm : ∀ p ∈ [f], Directed p := by
    simpa only [forall_mem_singleton] using (show Directed f from .inl hf)
  have h := ha.stable hm (by simpa using Comparable.refl f)
  simpa [values,f] using h

lemma stable_two {b c δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hbc : b+δ ≤ c-δ) :
    Stable [b,c] [b+δ,c-δ] := by
  let f : Curve := fun t => b + δ*t
  let g : Curve := fun t => c - δ*t
  have hf : MonotoneOn f unitTime :=
    fun _ _ _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_left h hδ)
  have hg : AntitoneOn g unitTime :=
    fun _ _ _ _ h => sub_le_sub_left (mul_le_mul_of_nonneg_left h hδ) _
  have hn (t : ℝ) (ht : t ∈ unitTime) : 0 ≤ f t := add_nonneg hb (mul_nonneg hδ ht.1)
  have hfg (t : ℝ) (ht : t ∈ unitTime) : f t ≤ g t := by
    dsimp [f, g]
    linarith only [hbc,mul_le_mul_of_nonneg_left ht.2 hδ]
  have ha : Arc [f,g] := by
    constructor
    · simp
      exact ⟨contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id),
        contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)⟩
    · intro t ht
      simp [values, hn t ht, (hn t ht).trans (hfg t ht)]
    · intro s hs t ht hst
      have he : g s - (f t - f s) = g t := by dsimp [g,f]; ring
      have h := arcL₂ (hn s hs) (sub_nonneg.mpr (hf hs ht hst))
        (by rw [add_sub_cancel,he]; exact hfg t ht)
      rw [add_sub_cancel,he] at h
      exact h
  have h : Comparable f g 0 1 := .inl hfg
  have he := ha.stable (by
    simp
    exact ⟨.inl hf,.inr hg⟩) (by
      simp
      exact ⟨⟨.refl _,h⟩,h.symm,.refl _⟩)
  simpa [values,f,g] using he

private lemma two_curves {m : ℕ} (f g : Curve)
    (df : ContDiffOn ℝ ∞ f unitTime) (dg : ContDiffOn ℝ ∞ g unitTime)
    (hf : AntitoneOn f unitTime) (hg : MonotoneOn g unitTime)
    (hn : ∀ t ∈ unitTime, 0 < f t) (hfg : ∀ t ∈ unitTime, f t ≤ g t)
    (hp : ∀ s ∈ unitTime, ∀ t ∈ unitTime, g t * f t^m = g s * f s^m) :
    Stable (g 0 :: replicate m (f 0)) (g 1 :: replicate m (f 1)) := by
  have mem {p} (h : p ∈ g :: replicate m f) : p = f ∨ p = g := by
    rcases mem_cons.mp h with rfl|h
    · exact .inr rfl
    exact .inl (mem_replicate.mp h).2
  have ha : Arc (g :: replicate m f) := by
    constructor
    · intro p h
      rcases mem h with rfl|rfl
      · exact df
      exact dg
    · intro t ht
      simp only [values,map_cons,map_replicate]
      exact nn_cons.mpr ⟨(hn t ht).le.trans (hfg t ht),NN.repl (hn t ht).le _⟩
    · intro s hs t ht hst
      simp only [values,map_cons,map_replicate]
      exact arcL₃ (hn t ht) (hf hs ht hst) (hfg s hs) (hg hs ht hst) (hp s hs t ht)
  have h : Comparable f g 0 1 := .inl hfg
  have he := ha.stable (by
    intro p hp'
    rcases mem hp' with rfl|rfl
    · exact .inr hf
    exact .inl hg) (by
      intro p hp' q hq'
      rcases mem hp' with rfl|rfl <;> rcases mem hq' with rfl|rfl
      · exact .refl _
      · exact h
      · exact h.symm
      exact .refl _)
  simpa only [values,map_cons,map_replicate] using he

lemma stable_three {a c d C : ℝ} {m : ℕ}
    (hd : 0 < d) (hda : d < a) (hac : a ≤ c)
    (hp : C*d^m = c*a^m) :
    Stable (c :: replicate m a) (C :: replicate m d) := by
  let f : Curve := fun t => a-(a-d)*t
  let g : Curve := fun t => c*a^m/(f t)^m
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
  simpa only [hf₀,hf₁,hg₀,hg₁] using two_curves (m := m) f g df dg hf hg hn hfg
    (fun s hs t ht => (he t ht).trans (he s hs).symm)

end KL.Smooth

#print axioms KL.Smooth.stable_three
end

/- ======== 13   KLFlow ======== -/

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

/- ======== 14   KLFiniteMotionSteps ======== -/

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

/- ======== 15   KLFiniteChainBasic ======== -/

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

/- ======== 16   KLFiniteChainBudget ======== -/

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

/- ======== 17   KLFiniteChainBatch ======== -/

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

/- ======== 18   KLFiniteChainStages ======== -/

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

/- ======== 19   KLFiniteChain ======== -/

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

/- ======== 20   KLSmoothPath ======== -/

/-!
# Smooth monotone interpolation for the logarithmic order

Klemeš, Example 1(a) following Conjecture 16, arXiv:0806.2686.
All coordinates remain in the closed decreasing chamber. Equal entries
and zero entries are allowed at either endpoint.
-/

noncomputable section
namespace KL
open List Set
open scoped ContDiff

namespace Smooth

lemma stable_four {a b c d B C : ℝ} {m : ℕ} (hd : 0 < d) (hab : a ≤ b)
    (hBC : B ≤ C) (h : RootArc a b c d B C m) :
    Stable (b :: c :: replicate m a) (B :: C :: replicate m d) := by
  obtain ⟨f,g,k,df,dg,dk,hf₀,hg₀,hk₀,hf₁,hg₁,hk₁,hf,hg,hk,he⟩ := h
  have h₀ : (0:ℝ) ∈ unitTime := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ unitTime := right_mem_Icc.mpr zero_le_one
  have hn (t : ℝ) (ht : t ∈ unitTime) : 0 < f t :=
    hd.trans_le (hf₁.symm.trans_le (hf ht h₁ ht.2))
  have hfg (t : ℝ) (ht : t ∈ unitTime) : f t ≤ g t :=
    (hf h₀ ht ht.1).trans (hf₀.trans_le (hab.trans (hg₀.symm.trans_le (hg h₀ ht ht.1))))
  have hgk (t : ℝ) (ht : t ∈ unitTime) : g t ≤ k t :=
    (hg ht h₁ ht.2).trans (hg₁.trans_le (hBC.trans (hk₁.symm.trans_le (hk ht h₁ ht.2))))
  have mem {p} (h : p ∈ g :: k :: replicate m f) : p = f ∨ p = g ∨ p = k := by
    rcases mem_cons.mp h with rfl|h
    · exact .inr (.inl rfl)
    rcases mem_cons.mp h with rfl|h
    · exact .inr (.inr rfl)
    exact .inl (mem_replicate.mp h).2
  have hl : Arc (g :: k :: replicate m f) := by
    constructor
    · intro p hp
      rcases mem hp with rfl|rfl|rfl
      · exact df
      · exact dg
      exact dk
    · intro t ht
      simp only [values,map_cons,map_replicate]
      have ng := (hn t ht).le.trans (hfg t ht)
      exact nn_cons.mpr ⟨ng,nn_cons.mpr ⟨ng.trans (hgk t ht),NN.repl (hn t ht).le _⟩⟩
    · intro s hs t ht hst
      simp only [values,map_cons,map_replicate]
      exact arcL₄ (hn t ht) (hf hs ht hst) (hfg s hs) (hg hs ht hst) (hgk t ht)
        (hk hs ht hst) ((he t ht).1.trans (he s hs).1.symm)
        ((he t ht).2.trans (he s hs).2.symm)
  have h₁₂ : Comparable f g 0 1 := .inl hfg
  have h₂₃ : Comparable g k 0 1 := .inl hgk
  have h₁₃ : Comparable f k 0 1 := .inl (fun t ht => (hfg t ht).trans (hgk t ht))
  have hpath := hl.stable (by
    intro p hp
    rcases mem hp with rfl|rfl|rfl
    · exact .inr hf
    · exact .inl hg
    exact .inr hk) (by
      intro p hp q hq
      rcases mem hp with rfl|rfl|rfl <;> rcases mem hq with rfl|rfl|rfl
      · exact .refl _
      · exact h₁₂
      · exact h₁₃
      · exact h₁₂.symm
      · exact .refl _
      · exact h₂₃
      · exact h₁₃.symm
      · exact h₂₃.symm
      exact .refl _)
  simpa only [values,map_cons,map_replicate,hg₀,hk₀,hf₀,hg₁,hk₁,hf₁] using hpath

theorem rich : RichMoves Stable where
  refl := Stable.refl
  trans := Stable.trans
  perm := Stable.perm
  append := Stable.append
  first := stable_one
  second := stable_two
  third := fun _ hd hda hac _ hp => stable_three hd hda hac hp
  fourth := fun hm hd hda hab hbc hbB hBC hCc hs hp =>
    stable_four hd hab hBC (root_arc hm hd hda hab hbc hbB hBC hCc hs hp)

end Smooth

theorem smooth_monotone_path {n : ℕ} {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) (hs : Antitone x) (ht : Antitone y)
    (hl : L (ofFn x) (ofFn y)) :
    ∃ γ : ℝ → Fin n → ℝ, ContDiff ℝ ∞ γ ∧
      (∀ t ≤ 0, γ t = x) ∧ (∀ t ≥ 1, γ t = y) ∧
      (∀ t, Antitone (γ t) ∧ ∀ i, 0 ≤ γ t i) ∧
      ∀ s t, s ≤ t → L (ofFn (γ s)) (ofFn (γ t)) := by
  have hn {z : Fin n → ℝ} (h : ∀ i, 0 ≤ z i) : NN (ofFn z) := by
    intro u hu
    obtain ⟨i,rfl⟩ := mem_ofFn.mp hu
    exact h i
  obtain ⟨_,hchain,_⟩ := short_chain_of_L (hn hx) (hn hy) hl (by simp)
  have hp : Smooth.Stable (ofFn x) (ofFn y) := hchain.realize Smooth.rich
  have hq : Smooth.Path (ofFn x) (ofFn y) := by simpa using hp [] nn_nil
  obtain ⟨m,γ,hd,h₀,h₁,hx',hy',hn',hl'⟩ := hq
  have he : n = m := by simpa using hx'.length_eq
  subst m
  have h₀' := Smooth.unique hs (hn' 0).1 hx'
  have h₁' := Smooth.unique ht (hn' 1).1 hy'
  exact ⟨γ,hd,fun t h => (h₀ t h).trans h₀'.symm,fun t h => (h₁ t h).trans h₁'.symm,
    fun t => ⟨(hn' t).1,fun i => (hn' t).2 _ (mem_ofFn.mpr ⟨i,rfl⟩)⟩,hl'⟩

theorem L_iff_short_chain {x y : List ℝ} (hx : NN x) (hy : NN y)
    (hlen : x.length = y.length) :
    L x y ↔ ∃ k : ℕ, MoveChain k x y ∧ k ≤ max (min 1 x.length) (2*x.length - 2) := by
  refine ⟨fun hl => short_chain_of_L hx hy hl hlen, ?_⟩
  rintro ⟨k,hk,_⟩
  have hp : Smooth.Path x y := by simpa using (hk.realize Smooth.rich) [] nn_nil
  obtain ⟨_,_,_,_,_,hx',hy',_,h⟩ := hp
  exact (h _ _ zero_le_one).perm hx'.symm hy'.symm

end KL

#print axioms KL.L_iff_short_chain
#print axioms KL.Smooth.rich
#print axioms KL.smooth_monotone_path
end

/- ======== 21   KLPrinciple ======== -/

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

/- ======== 22   KLCompact ======== -/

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

/- ======== 23   KLImprove ======== -/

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

/- ======== 24   KLFactor ======== -/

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

/- ======== 25   KLMoves ======== -/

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

/- ======== 26   KLForward ======== -/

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

/- ======== 27   KLLimit ======== -/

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

/- ======== 28   KLReverse ======== -/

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

/- ======== 29   KLTheorem ======== -/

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

/- ======== 30   KLSmoothExplicit ======== -/

/-!
# Explicit smooth path theorems

The same path preserves all thresholds and all polynomial coefficients.
-/

noncomputable section
namespace KL
open List Polynomial
open scoped ContDiff

theorem smooth_logarithmic_path {n : ℕ} {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) (hs : Antitone x) (ht : Antitone y)
    (hl : ∀ t : ℝ, 0 < t →
      (∑ i, (min (x i) t + t * max (Real.log (x i/t)) 0)) ≤
      (∑ i, (min (y i) t + t * max (Real.log (y i/t)) 0))) :
    ∃ γ : ℝ → Fin n → ℝ, ContDiff ℝ ∞ γ ∧
      (∀ u ≤ 0, γ u = x) ∧ (∀ u ≥ 1, γ u = y) ∧
      (∀ u, Antitone (γ u) ∧ ∀ i, 0 ≤ γ u i) ∧
      (∀ u v, u ≤ v → ∀ t : ℝ, 0 < t →
        (∑ i, (min (γ u i) t + t * max (Real.log (γ u i/t)) 0)) ≤
        (∑ i, (min (γ v i) t + t * max (Real.log (γ v i/t)) 0))) ∧
      ∀ u v, u ≤ v → ∀ k r : ℕ, 1 ≤ r →
        (∏ i, ∑ j ∈ Finset.range (r+1), C ((γ u i)^j/(j.factorial:ℝ)) * X^j).coeff k ≤
        (∏ i, ∑ j ∈ Finset.range (r+1), C ((γ v i)^j/(j.factorial:ℝ)) * X^j).coeff k := by
  have h : L (ofFn x) (ofFn y) := by
    intro t ht'
    rw [psi_vector hx ht',psi_vector hy ht']
    exact hl t ht'
  obtain ⟨γ,hd,h₀,h₁,hn,hle⟩ := smooth_monotone_path hx hy hs ht h
  refine ⟨γ,hd,h₀,h₁,hn,?_,?_⟩
  · intro u v huv t ht'
    rw [← psi_vector (hn u).2 ht',← psi_vector (hn v).2 ht']
    exact hle _ _ huv _ ht'
  · intro u v huv k r hr
    rw [← F_vector,← F_vector]
    exact FOrder_of_L (nn_vector (hn u).2) (nn_vector (hn v).2) (hle _ _ huv) r hr k

theorem smooth_coefficient_path {n : ℕ} {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) (hs : Antitone x) (ht : Antitone y)
    (hf : FOrder (ofFn x) (ofFn y)) :
    ∃ γ : ℝ → Fin n → ℝ, ContDiff ℝ ∞ γ ∧
      (∀ t ≤ 0, γ t = x) ∧ (∀ t ≥ 1, γ t = y) ∧
      (∀ t, Antitone (γ t) ∧ ∀ i, 0 ≤ γ t i) ∧
      ∀ s t, s ≤ t → FOrder (ofFn (γ s)) (ofFn (γ t)) := by
  obtain ⟨γ,hd,h₀,h₁,hn,hle⟩ := smooth_monotone_path hx hy hs ht
    (L_of_FOrder (nn_vector hx) (nn_vector hy) hf)
  exact ⟨γ,hd,h₀,h₁,hn,fun s t h =>
    FOrder_of_L (nn_vector (hn s).2) (nn_vector (hn t).2) (hle s t h)⟩

end KL

#check KL.smooth_logarithmic_path
#print axioms KL.smooth_logarithmic_path
#print axioms KL.smooth_coefficient_path
end

/- ======== 31   KLFiniteChainLower ======== -/

/-!
# A support obstruction to shorter algebraic chains

A move can create at most one positive coordinate. The zero vector and
a point mass give examples requiring exactly n and n − 1 moves,
respectively. The latter example lies in the probability simplex.
-/

noncomputable section
namespace KL
open List

variable {x y : List ℝ} {k : ℕ}

def positiveCount (x : List ℝ) : ℕ := (x.filter fun u => decide (0 < u)).length

def FewestMoves (k : ℕ) (x y : List ℝ) : Prop :=
  MoveChain k x y ∧ ∀ j : ℕ, MoveChain j x y → k ≤ j

private lemma positiveCount_full (hx : ∀ u ∈ x, 0 < u) : positiveCount x = x.length := by
  induction x with
  | nil => rfl
  | cons a w ih =>
      have ha := hx a mem_cons_self
      have hw := ih (fun u hu => hx u (mem_cons_of_mem _ hu))
      simp only [positiveCount,filter_cons,decide_eq_true_eq,if_pos ha,length_cons] at hw ⊢
      rw [hw]

private lemma positiveCount_zero (n : ℕ) : positiveCount (replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [positiveCount,replicate_succ,filter_cons,decide_eq_true_eq,if_neg (lt_irrefl (0:ℝ))]
      exact ih

private lemma positiveCount_perm (hp : x ~ y) : positiveCount x = positiveCount y :=
  (hp.filter _).length_eq

private lemma positiveCount_append (x y : List ℝ) :
    positiveCount (x ++ y) = positiveCount x + positiveCount y := by
  simp [positiveCount]

private lemma positiveCount_le_length (x : List ℝ) : positiveCount x ≤ x.length :=
  length_filter_le _ _

lemma AlgebraicMove.positiveCount_le (h : AlgebraicMove x y) :
    positiveCount y ≤ positiveCount x + 1 := by
  have hlen := (positiveCount_le_length y).trans_eq h.length_eq.symm
  cases h with
  | first _ _ => exact hlen.trans (by simp)
  | @second b c δ hb hd he =>
      by_cases hc : 0 < c
      · have hpos : 1 ≤ positiveCount [b,c] := by
          unfold positiveCount
          simp only [filter_cons,decide_eq_true_eq,if_pos hc]
          split <;> simp
        exact hlen.trans (by simp only [length_cons,length_nil]; omega)
      have hδ : δ = 0 := by linarith
      subst δ
      simp
  | @third a c d C m hm hd ha hc hC he =>
      have ha0 := hd.trans ha
      have hc0 := ha0.trans_le hc
      have hpos : ∀ u ∈ c :: replicate m a, 0 < u := by
        intro u hu
        rcases mem_cons.mp hu with rfl|hu
        · exact hc0
        obtain ⟨_,rfl⟩ := mem_replicate.mp hu
        exact ha0
      rw [positiveCount_full hpos]
      exact hlen.trans (Nat.le_succ _)
  | @fourth a b c d B C m hm hd ha hb hc hB hBC hC hadd hprod =>
      have ha0 := hd.trans ha
      have hb0 := ha0.trans_le hb
      have hc0 := hb0.trans hc
      have hpos : ∀ u ∈ b :: c :: replicate m a, 0 < u := by
        intro u hu
        rcases mem_cons.mp hu with rfl|hu
        · exact hb0
        rcases mem_cons.mp hu with rfl|hu
        · exact hc0
        obtain ⟨_,rfl⟩ := mem_replicate.mp hu
        exact ha0
      rw [positiveCount_full hpos]
      exact hlen.trans (Nat.le_succ _)

/-- The increase of support size is a lower bound for the number of moves. -/
theorem MoveChain.positiveCount_le (h : MoveChain k x y) :
    positiveCount y ≤ positiveCount x + k := by
  induction h with
  | zero _ hp => rw [positiveCount_perm hp,Nat.add_zero]
  | step _ p g _ q ih =>
      have h₁ := positiveCount_perm p
      have h₂ := positiveCount_perm q
      rw [positiveCount_append] at h₁ h₂
      have h₃ := g.positiveCount_le
      omega

private lemma chain_from_zero (hy : NN y) : MoveChain y.length (replicate y.length 0) y := by
  induction y with
  | nil => exact .zero nn_nil (.refl _)
  | cons a w ih =>
      obtain ⟨ha,hw⟩ := nn_cons.mp hy
      have hstep : MoveChain 1 (0 :: w) (a :: w) := by
        simpa using MoveChain.single (.first (le_refl (0:ℝ)) ha) hw
      rw [length_cons, replicate_succ]
      exact ((ih hw).cons (a := 0) le_rfl).trans hstep

/-- In the nonnegative orthant, the zero vector and the all-ones vector
are comparable and their exact move distance is n. -/
theorem exact_zero_chain (n : ℕ) :
    ∃ x y : List ℝ, NN x ∧ NN y ∧ x.length = n ∧ y.length = n ∧ L x y ∧ FewestMoves n x y := by
  let x : List ℝ := replicate n 0
  let y : List ℝ := replicate n 1
  have hx : NN x := NN.repl le_rfl _
  have hy : NN y := NN.repl zero_le_one _
  have hpos : ∀ v ∈ y, 0 < v := by
    intro v hv
    obtain ⟨_,rfl⟩ := mem_replicate.mp hv
    exact zero_lt_one
  have hyl : y.length = n := length_replicate
  refine ⟨x,y,hx,hy,length_replicate,hyl,?_,?_,?_⟩
  · apply barrier hx hy (a := 0) (M := 1) le_rfl
    · intro u hu
      exact (mem_replicate.mp hu).2.le
    · simp [x,y,sum_replicate,nsmul_eq_mul]
    · exact fun _ ht ht' => False.elim (ht.not_ge ht')
    have he : (x.filter fun u => decide (0 < u ∧ u < 1)) = [] := by
      apply filter_eq_nil_iff.mpr
      intro u hu hh
      exact (of_decide_eq_true hh).1.not_ge (mem_replicate.mp hu).2.le
    rw [he]
    exact Nat.zero_le _
  · simpa only [hyl,x] using chain_from_zero hy
  intro j hj
  have h := hj.positiveCount_le
  rw [positiveCount_full hpos,hyl,show positiveCount x = 0 from positiveCount_zero n] at h
  omega

/-- A point mass and the uniform probability vector in dimension n have
exact move distance n − 1. -/
theorem exact_probability_chain (n : ℕ) (hn : 1 ≤ n) :
    ∃ x y : List ℝ, NN x ∧ NN y ∧ x.length = n ∧ y.length = n ∧
      x.sum = 1 ∧ y.sum = 1 ∧ L x y ∧ FewestMoves (n-1) x y := by
  let w : List ℝ := replicate (n-1) 0
  let x : List ℝ := 1 :: w
  let y : List ℝ := replicate n (n:ℝ)⁻¹
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 < (n:ℝ)⁻¹ := inv_pos.mpr hn0
  have hx : NN x := nn_cons.mpr ⟨zero_le_one,NN.repl le_rfl _⟩
  have hy : NN y := NN.repl ha.le _
  have hpos : ∀ v ∈ y, 0 < v := by
    intro v hv
    obtain ⟨_,rfl⟩ := mem_replicate.mp hv
    exact ha
  have hxl : x.length = n := by simp only [x,w,length_cons,length_replicate]; omega
  have hyl : y.length = n := length_replicate
  have hxs : x.sum = 1 := by simp [x,w,sum_replicate]
  have hys : y.sum = 1 := by
    simp only [y,sum_replicate,nsmul_eq_mul,mul_inv_cancel₀ hn0.ne']
  let M := (n:ℝ)⁻¹
  have hM : ∀ v ∈ y, v ≤ M := fun _ hv => (mem_replicate.mp hv).2.le
  have hw : ∀ v ∈ w, v ≤ 0 := fun _ hv => (mem_replicate.mp hv).2.le
  have hL : L x y := barrier hx hy (a := 0) le_rfl hM (hxs.trans hys.symm).le
    (fun _ ht ht' => False.elim (ht.not_ge ht')) (at_most_one _ (fun v hv _ => hw v hv))
  have hmin (j : ℕ) (hj : MoveChain j x y) : n-1 ≤ j := by
    have h := hj.positiveCount_le
    have hcx : positiveCount x = 1 := by
      have hw0 : positiveCount w = 0 := positiveCount_zero _
      simp [x,positiveCount] at hw0 ⊢
      exact hw0
    rw [positiveCount_full hpos,hyl,hcx] at h
    omega
  obtain ⟨k,hk,hcost⟩ := Counted.equal_chain hx hy hL (hxs.trans hys.symm)
    (hxl.trans hyl.symm) hM
  have hbudget : Counted.budget x M = 0 := by
    have h := Counted.reserve_cons_le (w := w) (M := M) (b := 1)
      (fun v hv _ => (hw v hv).trans zero_le_one)
    have hempty : Counted.lowerLevels w M = ∅ := by
      ext v
      simp only [Counted.mem_lowerLevels,Finset.notMem_empty,iff_false]
      exact fun h => h.2.1.not_ge (hw v h.1)
    simp only [Counted.countBelow,hempty,Finset.card_empty] at h
    unfold Counted.budget x
    omega
  rw [hxl,hbudget] at hcost
  have he : k = n-1 := by have := hmin k hk; omega
  exact ⟨x,y,hx,hy,hxl,hyl,hxs,hys,hL,he ▸ hk,hmin⟩

end KL

#print axioms KL.MoveChain.positiveCount_le
#print axioms KL.exact_zero_chain
#print axioms KL.exact_probability_chain
end
