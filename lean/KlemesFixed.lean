/-
Disconnected intervals of products of truncated exponentials. Lean 4.24.0 / Mathlib v4.24.0.
Self-contained project source. No project .olean files are imported.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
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

/- ======== 02   KLFactor ======== -/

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

/- ======== 03   KLMode ======== -/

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

/- ======== 04   KLLists ======== -/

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

/- ======== 05   KLMoves ======== -/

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

/- ======== 06   KLLimit ======== -/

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

/- ======== 07   KLReverse ======== -/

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

/- ======== 08   KLModeProduct ======== -/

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

/- ======== 09   KLSlopes ======== -/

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

/- ======== 10   KLBarrier ======== -/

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

/- ======== 11   KLGeometry ======== -/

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

/- ======== 12   KLPrinciple ======== -/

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

/- ======== 13   KLCompact ======== -/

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

/- ======== 14   KLFlow ======== -/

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

/- ======== 15   KLImprove ======== -/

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

/- ======== 16   KLForward ======== -/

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

/- ======== 17   KLTheorem ======== -/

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

/- ======== 18   KLInfBasic ======== -/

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

/- ======== 19   KLInfReverse ======== -/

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

/- ======== 20   KLSeparation ======== -/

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

/- ======== 21   KLInfSmall ======== -/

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

/- ======== 22   KLInfForward ======== -/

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

/- ======== 23   KLSparse ======== -/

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

/- ======== 24   KLWindow ======== -/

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

/- ======== 25   KLSampling ======== -/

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

/- ======== 26   KLUniversal ======== -/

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

/- ======== 27   KLOccupancy ======== -/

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

/- ======== 28   KLProbability ======== -/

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

/- ======== 29   KLTouch ======== -/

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

/- ======== 30   KLScale ======== -/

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

/- ======== 31   KLModeLower ======== -/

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
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Set.Icc l U, ∀ k r : ℕ, 1 ≤ r →
      modalDegree r y t ≤ k → k ≤ total r y t →
      Real.exp ((r:ℝ)*Psi y t/t) ≤
        ((r:ℝ)+1)^(4*y.length) * B * (F k r y * ((r:ℝ)/t)^k) := by
  induction y with
  | nil =>
    refine ⟨1,one_pos,fun t _ k r _ _ hhi => ?_⟩
    have hk : k = 0 := Nat.eq_zero_of_le_zero hhi
    simp [hk,Psi,F,gen]
  | cons u y ih =>
    have hu := hy u List.mem_cons_self
    have hy' : ∀ v ∈ y, 0 < v := fun v hv => hy v (List.mem_cons_of_mem _ hv)
    have hnn : NN y := fun v hv => (hy' v hv).le
    have hU0 := hl.trans_le hU
    obtain ⟨B,hB,h⟩ := ih hy'
    refine ⟨((1+u/l)*(1+U/u))*B,by positivity,?_⟩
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
theorem lower_cost {y : List ℝ} (hy : ∀ u ∈ y, 0 < u) {l U : ℝ}
    (hl : 0 < l) (hU : l ≤ U) :
    ∃ (m : ℕ) (B : ℝ), 0 < B ∧ ∀ t ∈ Set.Icc l U, ∀ k r : ℕ, 1 ≤ r →
      (r:ℝ) * modalSlope y t = (k:ℝ) →
      Real.exp ((r:ℝ)*Psi y t/t) ≤
        ((r:ℝ)+1)^m * B * (F k r y * ((r:ℝ)/t)^k) := by
  obtain ⟨B,hB,h⟩ := UpperRounding.aux hy hl hU
  refine ⟨4*y.length,B,hB,?_⟩
  intro t ht k r hr he
  have hnn : NN y := fun u hu => (hy u hu).le
  have h₁ := (modalDegree_bounds hnn (hl.trans_le ht.1) r).2
  have h₂ := UpperRounding.real_le_total r y t
  rw [he] at h₁ h₂
  exact h t ht k r hr (Nat.cast_le.mp h₁) (Nat.cast_le.mp h₂)

end KL

#print axioms KL.lower_cost
end

/- ======== 32   KLCells ======== -/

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

/- ======== 33   KLUniform ======== -/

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

/- ======== 34   KLTestSet ======== -/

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

/- ======== 35   KLTouchPsi ======== -/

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

/- ======== 36   KLTouchCoeff ======== -/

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

/- ======== 37   KLSmall ======== -/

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

/- ======== 38   KLSection ======== -/

/-!
# Stability of an empty section of a coefficient interval

A sum bound makes the witnesses locally compact. It is automatic for the
order using degrees from r through n*r, by the degree-r identity.
-/

noncomputable section
namespace KL.Section
open List Set Filter Topology

abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n r : ℕ}

def Band (r : ℕ) (x y z : Vec n) : Prop :=
  (∀ i, 0 ≤ z i) ∧ Antitone z ∧ (ofFn z).sum ≤ (ofFn y).sum ∧
  ∀ k : ℕ, r ≤ k → k ≤ n*r →
    F k r (ofFn x) ≤ F k r (ofFn z) ∧ F k r (ofFn z) ≤ F k r (ofFn y)

def Avoid (r : ℕ) (T : Vec n → ℝ) (c : ℝ) (x y : Vec n) : Prop :=
  ∀ z : Vec n, Band r x y z → T z ≠ c

lemma sum_cont (n : ℕ) : Continuous (fun v : Vec n => (ofFn v).sum) := by
  simp_rw [List.sum_ofFn]
  exact continuous_finset_sum _ (fun i _ => continuous_apply i)

lemma coeff_cont (n : ℕ) (hr : 1 ≤ r) (k : ℕ) :
    Continuous (fun v : Vec n => F k r (ofFn v)) := continuous_gen_ofFn n hr k

private lemma band_closed {U : Type} [TopologicalSpace U]
    (hr : 1 ≤ r) {p q f : U → Vec n}
    (hp : Continuous p) (hq : Continuous q) (hf : Continuous f) :
    IsClosed {u | Band r (p u) (q u) (f u)} := by
  have h (i : Fin n) : Continuous (fun u => f u i) := (continuous_apply i).comp hf
  have ha : IsClosed {u | Antitone (f u)} := by
    unfold Antitone
    exact closed_forall (fun i => closed_forall (fun j => closed_forall
      (fun _ => isClosed_le (h j) (h i))))
  have hc (k : ℕ) : IsClosed {u | F k r (ofFn (p u)) ≤ F k r (ofFn (f u)) ∧
      F k r (ofFn (f u)) ≤ F k r (ofFn (q u))} := by
    have he := coeff_cont n hr k
    exact (isClosed_le (he.comp hp) (he.comp hf)).inter (isClosed_le (he.comp hf) (he.comp hq))
  exact (closed_forall (fun i => isClosed_le continuous_const (h i))).inter (ha.inter
    ((isClosed_le ((sum_cont n).comp hf) ((sum_cont n).comp hq)).inter
      (closed_forall (fun k => closed_forall (fun _ => closed_forall (fun _ => hc k))))))

/-- The lack of a point on a continuous level inside the coefficient
interval persists for all endpoint pairs in an open neighborhood. -/
theorem avoid_open (hr : 1 ≤ r) {T : Vec n → ℝ} (hT : Continuous T) (c : ℝ) :
    IsOpen {p : Vec n × Vec n | Avoid r T c p.1 p.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x,y⟩ (h : Avoid r T c x y)
  let M := (ofFn y).sum + 1
  let K := Icc (0 : Vec n) (fun _ => M)
  have hK : IsCompact K := isCompact_Icc
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U := (Vec n × Vec n) × K
  let f : U → Vec n := fun p => p.2.val
  have hf : Continuous f := continuous_subtype_val.comp continuous_snd
  let S : Set U := {p | Band r p.1.1 p.1.2 (f p) ∧ T (f p) = c}
  have hS : IsClosed S :=
    (band_closed hr (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
      hf).inter (isClosed_eq (hT.comp hf) continuous_const)
  have he : (x,y) ∈ (Prod.fst '' S)ᶜ := by
    rintro ⟨⟨⟨a,b⟩,z⟩,⟨hz,ht⟩,e⟩
    change (a,b) = (x,y) at e
    cases e
    exact h z.val hz ht
  have h1 := (isClosedMap_fst_of_compactSpace S hS).isOpen_compl.mem_nhds he
  have h2 : {p : Vec n × Vec n | (ofFn p.2).sum < M} ∈ 𝓝 (x,y) :=
    (isOpen_lt ((sum_cont n).comp continuous_snd) continuous_const).mem_nhds
      (by change (ofFn y).sum < (ofFn y).sum + 1; linarith)
  apply mem_of_superset (inter_mem h1 h2)
  rintro ⟨a,b⟩ ⟨ha,hb⟩ z hz ht
  change (ofFn b).sum < M at hb
  have hbound : z ∈ K := by
    refine ⟨hz.1,fun i => ?_⟩
    have hle : z i ≤ (ofFn z).sum :=
      List.single_le_sum (nn_vector hz.1) _ (mem_ofFn.mpr ⟨i,rfl⟩)
    exact hle.trans (hz.2.2.1.trans hb.le)
  exact ha ⟨((a,b),⟨z,hbound⟩),⟨hz,ht⟩,rfl⟩

theorem no_path_of_avoid {x y : Vec n} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hy : ∀ i, 0 ≤ y i) {T : Vec n → ℝ} {c : ℝ} (hT : Continuous T)
    (hl : T x < c) (hu : c < T y) (ha : Avoid r T c x y) :
    ¬ ∃ γ : ℝ → Vec n, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
      (∀ t ∈ Icc (0:ℝ) 1, Antitone (γ t) ∧ ∀ i, 0 ≤ γ t i) ∧
      (∀ k : ℕ, r ≤ k → k ≤ n*r → MonotoneOn (fun t => F k r (ofFn (γ t))) (Icc 0 1)) := by
  rintro ⟨γ,hγ,h0,h1,hnn,hm⟩
  have hp : c ∈ Icc ((T ∘ γ) 0) ((T ∘ γ) 1) := by
    simp only [Function.comp_apply,h0,h1]
    exact ⟨hl.le,hu.le⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one (hT.comp_continuousOn hγ) hp
  have hc (k : ℕ) (hk : r ≤ k) (hk' : k ≤ n*r) :
      F k r (ofFn x) ≤ F k r (ofFn (γ t)) ∧ F k r (ofFn (γ t)) ≤ F k r (ofFn y) := by
    have h := hm k hk hk'
    rw [← h0,← h1]
    exact ⟨h (left_mem_Icc.mpr zero_le_one) ht ht.1,h ht (right_mem_Icc.mpr zero_le_one) ht.2⟩
  obtain ⟨hs,hz⟩ := hnn t ht
  have hle := (mass_comparison (nn_vector hz) (nn_vector hy) hr le_rfl).mp
    (hc r le_rfl (Nat.le_mul_of_pos_left r hn)).2
  exact ha (γ t) ⟨hz,hs,hle,hc⟩ he

end KL.Section

#print axioms KL.Section.avoid_open
#print axioms KL.Section.no_path_of_avoid
end

/- ======== 39   KLSectionExtend ======== -/

/-!
# Adding a common small positive coordinate

At zero the top coefficient forces the smallest entry of a putative
point on the section to vanish. Strict comparison after adding a positive
entry follows from a single positive summand in every convolution.
-/

noncomputable section
namespace KL.Section
open List Polynomial Set Filter Topology

variable {n r : ℕ} {x y : Vec n}

def cut (z : Vec (n+1)) : Vec n := fun i => z i.castSucc
def grow (v : Vec n) (a : ℝ) : Vec (n+1) := Fin.snoc (α := fun _ => ℝ) v a

lemma cut_grow (v : Vec n) (a : ℝ) : cut (grow v a) = v := by
  funext i
  exact Fin.snoc_castSucc (α := fun _ => ℝ) a v i

lemma ofFn_cut (z : Vec (n+1)) :
    ofFn z = ofFn (cut z) ++ [z (Fin.last n)] := by
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl

lemma ofFn_grow (v : Vec n) (a : ℝ) : ofFn (grow v a) = ofFn v ++ [a] := by
  rw [ofFn_cut,cut_grow]
  simp [grow]

lemma cut_cont (n : ℕ) : Continuous (cut (n := n)) :=
  continuous_pi fun i => continuous_apply i.castSucc

lemma grow_cont (v : Vec n) : Continuous (grow v) := by
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [grow,Fin.snoc_last] using (continuous_id' : Continuous (fun a : ℝ => a))
  | cast i => simpa only [grow,Fin.snoc_castSucc] using (continuous_const (y := v i) :
      Continuous (fun _ : ℝ => v i))

def Strict (r : ℕ) (x y : Vec n) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n*r → F k r (ofFn x) < F k r (ofFn y)

theorem strict_grow (hn : 1 ≤ n) (hr : 1 ≤ r) (h : Strict r x y) {a : ℝ} (ha : 0 < a) :
    Strict r (grow x a) (grow y a) := by
  have hle (j : ℕ) : F j r (ofFn x) ≤ F j r (ofFn y) := by
    rcases Nat.eq_zero_or_pos j with h0|h0
    · rw [h0,F_zero,F_zero]
    by_cases hj : j ≤ n*r
    · exact (h j h0 hj).le
    rw [degree_bound _ (by simp; omega),degree_bound _ (by simp; omega)]
  intro k hk hu
  rw [ofFn_grow,ofFn_grow,F,F,gen_append,gen_append,coeff_mul,coeff_mul]
  apply Finset.sum_lt_sum
  · intro ij _
    apply mul_le_mul_of_nonneg_right (hle ij.1)
    have hh : gen r [a] = P r a := by simp [gen]
    rw [hh]
    exact P_pos r ha.le _
  let j := min k (n*r)
  have hj : 1 ≤ j := le_min hk (Nat.mul_pos hn hr)
  have hkj : k-j ≤ r := by
    rw [Nat.succ_mul] at hu
    unfold j
    omega
  refine ⟨(j,k-j),Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (min_le_left _ _)),?_⟩
  exact mul_lt_mul_of_pos_right (h j hj (min_le_right _ _))
    (F_pos (x := [a]) (by simpa) (by simpa using hkj))

lemma avoid_zero (hr : 1 ≤ r) {T : Vec n → ℝ} {c : ℝ} (h : Avoid r T c x y) :
    Avoid r (T ∘ cut) c (grow x 0) (grow y 0) := by
  intro z hz
  obtain ⟨hn,hs,hsum,hb⟩ := hz
  have hlast : z (Fin.last n) = 0 := by
    apply le_antisymm _ (hn _)
    by_contra! ht
    have hp : ∀ u ∈ ofFn z, 0 < u := by
      intro u hu
      obtain ⟨i,rfl⟩ := mem_ofFn.mp hu
      exact ht.trans_le (hs (Fin.le_last i))
    have hf := F_pos hp (r := r) (k := (n+1)*r) (by simp)
    have hg := (hb ((n+1)*r) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) le_rfl).2
    rw [ofFn_grow,show [(0:ℝ)] = replicate 1 0 by rfl,append_zero_F,
      degree_bound (ofFn y) (by simp only [length_ofFn,Nat.succ_mul]; omega)] at hg
    exact hf.not_ge hg
  have hz' : ofFn z = ofFn (cut z) ++ replicate 1 0 := by
    rw [ofFn_cut,hlast]
    rfl
  rw [hz',ofFn_grow] at hsum
  simp only [sum_append,sum_replicate,nsmul_zero,sum_cons,sum_nil,add_zero] at hsum
  apply h (cut z)
  refine ⟨fun i => hn _, fun i j hij => hs (Fin.castSucc_le_castSucc_iff.mpr hij),hsum,?_⟩
  intro k hk hk'
  have hc := hb k hk (hk'.trans (Nat.mul_le_mul_right _ (Nat.le_succ n)))
  rw [hz',ofFn_grow,ofFn_grow,show [(0:ℝ)] = replicate 1 0 by rfl] at hc
  simpa only [append_zero_F] using hc

end KL.Section

#print axioms KL.Section.strict_grow
#print axioms KL.Section.avoid_zero
end

/- ======== 40   KLSectionFamily ======== -/

/-!
# Strictly ordered rational obstructions in all larger dimensions
-/

noncomputable section
namespace KL.Section
open List Set Filter Topology

variable {n r : ℕ} {x y : Vec n}

def Good (x : Vec n) := (∀ i, 0 < x i) ∧ StrictAnti x
def RatVec (x : Vec n) := ∀ i, ∃ q : ℚ, x i = (q:ℝ)

def Example (n r : ℕ) : Prop :=
  ∃ (x y : Vec n) (T : Vec n → ℝ) (c : ℝ),
    Good x ∧ Good y ∧ RatVec x ∧ RatVec y ∧ Strict r x y ∧
    Continuous T ∧ T x < c ∧ c < T y ∧ Avoid r T c x y

private lemma good_grow (h : Good x) {a : ℝ} (ha : 0 < a) (hu : ∀ i, a < x i) :
    Good (grow x a) := by
  have hp : ∀ u ∈ ofFn x, 0 < u := by
    intro u hu'
    obtain ⟨i,rfl⟩ := mem_ofFn.mp hu'
    exact h.1 i
  have hh : ∀ u ∈ ofFn (grow x a), 0 < u := by
    rw [ofFn_grow,forall_mem_append]
    exact ⟨hp,by simpa⟩
  have hs : (ofFn (grow x a)).Pairwise (· > ·) := by
    rw [ofFn_grow]
    refine pairwise_append.mpr ⟨pairwise_ofFn.mpr (fun _ _ h' => h.2 h'),by simp,?_⟩
    intro u hu' v hv
    obtain ⟨i,rfl⟩ := mem_ofFn.mp hu'
    rw [mem_singleton.mp hv]
    exact hu i
  exact ⟨fun i => hh _ (mem_ofFn.mpr ⟨i,rfl⟩),fun _ _ h' => pairwise_ofFn.mp hs h'⟩

private lemma rat_grow (h : RatVec x) (a : ℚ) : RatVec (grow x (a:ℝ)) := by
  intro i
  induction i using Fin.lastCases with
  | last => exact ⟨a,by simp [grow]⟩
  | cast i => simpa only [grow,Fin.snoc_castSucc] using h i

private lemma near_small (h : Good x) : ∀ᶠ a : ℝ in 𝓝 0, ∀ i, a < x i :=
  eventually_all.mpr (fun i => gt_mem_nhds (h.1 i))

theorem Example.extend (hn : 1 ≤ n) (hr : 1 ≤ r) (e : Example n r) : Example (n+1) r := by
  obtain ⟨x,y,T,c,hx,hy,rx,ry,hs,hT,hl,hu,ha⟩ := e
  have hg : Continuous (fun a => (grow x a, grow y a)) :=
    (grow_cont x).prodMk (grow_cont y)
  have ht := hT.comp (cut_cont n)
  have hv : ∀ᶠ a : ℝ in 𝓝 0, Avoid r (T ∘ cut) c (grow x a) (grow y a) :=
    hg.continuousAt.eventually ((avoid_open hr ht c).mem_nhds (avoid_zero hr ha))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
    (show {a : ℝ | (∀ i, a < x i) ∧ (∀ i, a < y i) ∧
      Avoid r (T ∘ cut) c (grow x a) (grow y a)} ∈ 𝓝 0 from
      (near_small hx).and ((near_small hy).and hv))
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hδ
  obtain ⟨hxq,hyq,haq⟩ := hsub (show (q:ℝ) ∈ Metric.ball 0 δ by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hq]
    exact hq')
  exact ⟨_,_,_,_,good_grow hx hq hxq,good_grow hy hq hyq,rat_grow rx q,rat_grow ry q,
    strict_grow hn hr hs hq,ht,by simpa only [Function.comp_apply,cut_grow] using hl,
    by simpa only [Function.comp_apply,cut_grow] using hu,haq⟩

theorem Example.larger {m : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (e : Example m r) (h : m ≤ n) :
    Example n r := by
  induction n,h using Nat.le_induction with
  | base => exact e
  | succ n hn ih => exact ih.extend (hm.trans hn) hr

def Path (r : ℕ) (x y : Vec n) : Prop :=
  ∃ γ : ℝ → Vec n, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
    (∀ t ∈ Icc (0:ℝ) 1, Antitone (γ t) ∧ ∀ i, 0 ≤ γ t i) ∧
    (∀ k : ℕ, r ≤ k → k ≤ n*r → MonotoneOn (fun t => F k r (ofFn (γ t))) (Icc 0 1))

lemma good_open (n : ℕ) : IsOpen {x : Vec n | Good x} := by
  have hp : IsOpen {x : Vec n | ∀ i, 0 < x i} := by
    rw [setOf_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  have hs : IsOpen {x : Vec n | StrictAnti x} := by
    unfold StrictAnti
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply j) (continuous_apply i)
  exact hp.inter hs

lemma strict_open (n : ℕ) (hr : 1 ≤ r) :
    IsOpen {p : Vec n × Vec n | Strict r p.1 p.2} := by
  have he : {p : Vec n × Vec n | Strict r p.1 p.2} =
      {p | ∀ k : Fin (n*r), F (k.val+1) r (ofFn p.1) < F (k.val+1) r (ofFn p.2)} := by
    ext p
    constructor
    · intro h k
      exact h _ (Nat.succ_pos _) k.isLt
    intro h k hk hu
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact h ⟨k,hu⟩
  rw [he,setOf_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_lt
    ((coeff_cont n hr (k.val+1)).comp continuous_fst)
    ((coeff_cont n hr (k.val+1)).comp continuous_snd)

theorem Example.stable (hn : 1 ≤ n) (hr : 1 ≤ r) (e : Example n r) :
    ∃ x y : Vec n, RatVec x ∧ RatVec y ∧
      ∀ᶠ p in 𝓝 (x,y), Good p.1 ∧ Good p.2 ∧ Strict r p.1 p.2 ∧ ¬ Path r p.1 p.2 := by
  obtain ⟨x,y,T,c,hx,hy,rx,ry,hs,hT,hl,hu,ha⟩ := e
  refine ⟨x,y,rx,ry,?_⟩
  have h₁ : ∀ᶠ p in 𝓝 (x,y), Good p.1 :=
    (good_open n |>.preimage continuous_fst).mem_nhds hx
  have h₂ : ∀ᶠ p in 𝓝 (x,y), Good p.2 :=
    (good_open n |>.preimage continuous_snd).mem_nhds hy
  have h₃ : ∀ᶠ p in 𝓝 (x,y), Strict r p.1 p.2 := (strict_open n hr).mem_nhds hs
  have h₄ : ∀ᶠ p in 𝓝 (x,y), T p.1 < c :=
    (isOpen_lt (hT.comp continuous_fst) continuous_const).mem_nhds hl
  have h₅ : ∀ᶠ p in 𝓝 (x,y), c < T p.2 :=
    (isOpen_lt continuous_const (hT.comp continuous_snd)).mem_nhds hu
  have h₆ : ∀ᶠ p in 𝓝 (x,y), Avoid r T c p.1 p.2 := (avoid_open hr hT c).mem_nhds ha
  filter_upwards [h₁,h₂,h₃,h₄,h₅,h₆] with p a b d l u g
  exact ⟨a,b,d,no_path_of_avoid hn hr (fun i => (b.1 i).le) hT l u g⟩

end KL.Section

#print axioms KL.Section.Example.extend
#print axioms KL.Section.Example.stable
end

/- ======== 41   KLNatCoeff ======== -/

/-!
# Kernel-computable, integer-valued tests for fixed truncations

For an input triple of natural numbers we clear the three factorial
denominators. No arithmetic on floating-point or approximate data occurs.
-/

namespace KL.NatCoeff

noncomputable section

def acc (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun n s => s + f n)

lemma acc_succ (f : ℕ → ℕ) (n : ℕ) : acc f (n+1) = acc f n + f n := rfl

def conv (f g : ℕ → ℕ) (k : ℕ) :=
  acc (fun i => f i * g (k-i)) (k+1)

def entry (r a k : ℕ) :=
  if k ≤ r then a^k * (r.factorial / k.factorial) else 0

def triple (r a b c : ℕ) :=
  conv (entry r a) (conv (entry r b) (entry r c))

open Polynomial

lemma acc_cast (f : ℕ → ℕ) (n : ℕ) :
    (acc f n : ℝ) = ∑ i ∈ Finset.range n, (f i:ℝ) := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc_succ,Nat.cast_add,ih,Finset.sum_range_succ]

lemma conv_cast {f g : ℕ → ℕ} {p q : ℝ[X]} {a b : ℝ}
    (hp : ∀ i, (f i:ℝ) = a*p.coeff i) (hq : ∀ i, (g i:ℝ) = b*q.coeff i) (k : ℕ) :
    (conv f g k : ℝ) = (a*b)*(p*q).coeff k := by
  rw [conv,acc_cast,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_mul,hp,hq]
  ring

lemma entry_cast (r a i : ℕ) :
    (entry r a i:ℝ) = (r.factorial:ℝ)*(P r (a:ℝ)).coeff i := by
  rw [entry,coeff_P]
  split
  · rename_i hi
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_div (Nat.factorial_dvd_factorial hi)
      (show (i.factorial:ℝ) ≠ 0 by positivity)]
    ring
  simp

theorem triple_cast (r a b c k : ℕ) :
    (triple r a b c k:ℝ) = (r.factorial:ℝ)^3 * F k r [a,b,c] := by
  have h : gen r [] = 1 := by simp [gen]
  rw [triple,conv_cast (entry_cast r a) (conv_cast (entry_cast r b) (entry_cast r c)),
    F,gen_cons,gen_cons,gen_cons,h,mul_one]
  ring

def point (D a b c : ℕ) : List ℝ := [(a:ℝ)/D,(b:ℝ)/D,(c:ℝ)/D]

theorem triple_lt {D : ℕ} (hD : 0 < D) {r a b c p q s k : ℕ}
    (h : triple r a b c k < triple r p q s k) :
    F k r (point D a b c) < F k r (point D p q s) := by
  have conv_pt (i j l : ℕ) : point D i j l = scale (1/D) [i,j,l] := by
    simp [point,scale,div_eq_mul_inv,mul_comm]
  rw [conv_pt,conv_pt,scale_F,scale_F]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have h' : (triple r a b c k:ℝ) < triple r p q s k := by exact_mod_cast h
  rw [triple_cast,triple_cast] at h'
  exact (mul_lt_mul_iff_right₀ (by positivity)).mp h'

end
end KL.NatCoeff

#print axioms KL.NatCoeff.triple_lt

/- ======== 42   KLFoldData ======== -/

/-!
# A rational obstruction for the eighth truncation in dimension three

There are strict inequalities in every positive degree through 24.
All 26 comparisons below are checked by reduction in the Lean kernel.
-/

noncomputable section
namespace KL.Fold
open NatCoeff

def factor : ℝ := 1 + 1/1000000000
def A : List ℝ := [5,4605371/1000000,8400000/4605371]
def B : List ℝ := [15/2,50993/20000,112000/50993*factor]
def Z : List ℝ := [7,3,2]
def W : List ℝ := [7,3*factor,2]

private def D : ℕ := 234841683403000000000
private lemma Dpos : 0 < D := by decide

private lemma eqA : A = point D 1174208417015000000000 1081533078335357513000
    428341200000000000000 := by norm_num [A,point,D]
private lemma eqB : B = point D 1761312625522500000000 598764098088458950000
    515801552515801552000 := by norm_num [B,point,D,factor]
private lemma eqZ : Z = point D 1643891783821000000000 704525050209000000000
    469683366806000000000 := by norm_num [Z,point,D]
private lemma eqW : W = point D 1643891783821000000000 704525050913525050209
    469683366806000000000 := by norm_num [W,point,D,factor]

set_option maxHeartbeats 2000000 in
private theorem int_comparisons : ∀ k : Fin 24,
    triple 8 1174208417015000000000 1081533078335357513000 428341200000000000000 (k.val+1) <
    triple 8 1761312625522500000000 598764098088458950000 515801552515801552000 (k.val+1) := by
  decide +kernel

theorem strict_endpoints {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 24) :
    F k 8 A < F k 8 B := by
  rw [eqA,eqB]
  apply triple_lt Dpos
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact int_comparisons ⟨k,by omega⟩

theorem section19 : F 19 8 B < F 19 8 Z := by
  rw [eqB,eqZ]
  apply triple_lt Dpos
  decide +kernel

theorem section20 : F 20 8 W < F 20 8 A := by
  rw [eqW,eqA]
  apply triple_lt Dpos
  decide +kernel

end KL.Fold

#print axioms KL.Fold.strict_endpoints
#print axioms KL.Fold.section19
#print axioms KL.Fold.section20
end

/- ======== 43   KLFoldGate ======== -/

/-!
# A forbidden section for a fixed truncation

The two-dimensional comparison by sum and product turns two strict
numerical bounds into an obstruction for a whole plane of triples.
-/

noncomputable section
namespace KL.Fold
open List Set

private theorem compare {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b ≤ c+d) (hp : a*b ≤ c*d) (k : ℕ) :
    F k 8 [7,a,b] ≤ F k 8 [7,c,d] := by
  have h : L [a,b] [c,d] := (L_pair_iff (by simp [ha,hb]) (by simp [hc,hd]) rfl rfl).mpr
    ⟨by simpa using hs,by simpa using hp⟩
  have h' : L [7,a,b] [7,c,d] := by
    intro t ht
    rw [psi_cons,psi_cons]
    exact add_le_add le_rfl (h t ht)
  exact FOrder_of_L (by simp [ha,hb]) (by simp [hc,hd]) h' 8 (by decide) k

theorem section_empty {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h19 : F 19 8 [7,u,v] ≤ F 19 8 B)
    (h20 : F 20 8 A ≤ F 20 8 [7,u,v])
    (h24 : F 24 8 A ≤ F 24 8 [7,u,v])
    (h24' : F 24 8 [7,u,v] ≤ F 24 8 B) : False := by
  have hn : NN [7,u,v] := by simp [hu,hv]
  have hlo := (top_comparison (n := 3) (r := 8)
    (show NN A by norm_num [A]) hn rfl rfl (by decide)).mp h24
  have hhi := (top_comparison (n := 3) (r := 8) hn
    (show NN B by norm_num [B,factor]) rfl rfl (by decide)).mp h24'
  norm_num [A,B,factor] at hlo hhi
  rcases le_or_gt (u+v) 5 with h|h
  · have hw : F 20 8 [7,u,v] ≤ F 20 8 W :=
      compare hu hv (by norm_num [factor]) (by norm_num)
        (by unfold factor; linarith only [h]) (by unfold factor; linarith only [hhi]) _
    exact section20.not_ge (h20.trans hw)
  have hz : F 19 8 Z ≤ F 19 8 [7,u,v] :=
    compare (by norm_num) (by norm_num) hu hv (by linarith only [h]) (by linarith only [hlo]) _
  exact section19.not_ge (hz.trans h19)

/-- In particular the intersection of these coefficient constraints
with the nonnegative octant contains no continuous curve joining A to B.
Only the first coordinate needs to be continuous. -/
theorem no_curve (γ : ℝ → Fin 3 → ℝ)
    (hγ : ContinuousOn (fun t => γ t 0) (Icc 0 1))
    (h0 : ofFn (γ 0) = A) (h1 : ofFn (γ 1) = B)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, 0 ≤ γ t i)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∀ k ∈ ({19,20,24} : Set ℕ),
      F k 8 A ≤ F k 8 (ofFn (γ t)) ∧ F k 8 (ofFn (γ t)) ≤ F k 8 B) : False := by
  have e (t : ℝ) : ofFn (γ t) = [γ t 0,γ t 1,γ t 2] := by
    simp [List.ofFn_succ]
  rw [e,A] at h0
  rw [e,B] at h1
  have hi : (7:ℝ) ∈ Icc (γ 0 0) (γ 1 0) := by
    rw [(cons.inj h0).1,(cons.inj h1).1]
    norm_num
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hγ hi
  have H := hc t ht
  simp only [e,show γ t 0 = 7 from he] at H
  exact section_empty (hn t ht 1) (hn t ht 2) (H 19 (by simp)).2 (H 20 (by simp)).1
    (H 24 (by simp)).1 (H 24 (by simp)).2

theorem fixed_eight_no_path :
    (∀ k : ℕ, 1 ≤ k → k ≤ 24 → F k 8 A < F k 8 B) ∧
    ¬ ∃ γ : ℝ → Fin 3 → ℝ, ContinuousOn γ (Icc 0 1) ∧
      ofFn (γ 0) = A ∧ ofFn (γ 1) = B ∧ (∀ t ∈ Icc (0:ℝ) 1, ∀ i, 0 ≤ γ t i) ∧
      (∀ k : ℕ, 8 ≤ k → k ≤ 24 → MonotoneOn (fun t => F k 8 (ofFn (γ t))) (Icc 0 1)) := by
  refine ⟨fun _ => strict_endpoints,?_⟩
  rintro ⟨γ,hγ,h0,h1,hn,hm⟩
  apply no_curve γ ((continuous_apply 0).comp_continuousOn hγ) h0 h1 hn
  intro t ht k hk
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hk
  have h := hm k (by omega) (by omega)
  rw [← h0,← h1]
  exact ⟨h (left_mem_Icc.mpr zero_le_one) ht ht.1, h ht (right_mem_Icc.mpr zero_le_one) ht.2⟩

end KL.Fold

#print axioms KL.Fold.section_empty
#print axioms KL.Fold.no_curve
#print axioms KL.Fold.fixed_eight_no_path
end

/- ======== 44   KLQuarticCoeff ======== -/

/-!
# Four identities for the degree-three truncation on four variables

The elementary symmetric coordinates are grouped into two pairs.
Their use makes it possible to isolate a separating level of e₃.
-/

noncomputable section
namespace KL.Quartic
open Polynomial

def e1 (w x y z : ℝ) := (w+x)+(y+z)
def e2 (w x y z : ℝ) := w*x+y*z+(w+x)*(y+z)
def e3 (w x y z : ℝ) := w*x*(y+z)+(w+x)*(y*z)
def e4 (w x y z : ℝ) := (w*x)*(y*z)

private def pair (s p : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else if k = 1 then s else if k = 2 then s^2/2 else
  if k = 3 then s^3/6 else if k = 4 then p*(2*s^2-p)/12 else
  if k = 5 then s*p^2/12 else if k = 6 then p^3/36 else 0

set_option maxHeartbeats 800000 in
private lemma pair_eq (u v : ℝ) (k : ℕ) : F k 3 [u,v] = pair (u+v) (u*v) k := by
  by_cases hk : 6 < k
  · rw [degree_bound [u,v] (by simpa using hk)]
    unfold pair
    split_ifs <;> first | rfl | omega
  have hk' : k ≤ 6 := by omega
  have hg : gen 3 [u,v] = P 3 u * P 3 v := by simp [gen]
  rw [F,hg,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  interval_cases k <;>
    norm_num [pair,Finset.sum_range_succ,coeff_P,Nat.factorial] <;> ring

private lemma split_eq (w x y z : ℝ) (k : ℕ) :
    F k 3 [w,x,y,z] = ∑ i ∈ Finset.range (k+1),
      pair (w+x) (w*x) i * pair (y+z) (y*z) (k-i) := by
  have hg : gen 3 [w,x,y,z] = gen 3 [w,x] * gen 3 [y,z] := by
    simp [gen,mul_assoc]
  rw [F,hg,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pair_eq,← pair_eq]
  rfl

def h7 (a b c d : ℝ) := 2*b^2*c - 2*a*b*d - a*c^2 - 2*c*d
def h8 (a b c d : ℝ) := 2*b*c^2 - 4*a*c*d + d^2
def h9 (a c d : ℝ) := 2*c^3 - 3*a*d^2

set_option maxHeartbeats 800000 in
theorem eq7 (w x y z : ℝ) :
    72 * F 7 3 [w,x,y,z] =
      h7 (e1 w x y z) (e2 w x y z) (e3 w x y z) (e4 w x y z) := by
  rw [split_eq]
  norm_num [Finset.sum_range_succ,pair,e1,e2,e3,e4,h7]
  ring

set_option maxHeartbeats 800000 in
theorem eq8 (w x y z : ℝ) :
    144 * F 8 3 [w,x,y,z] =
      h8 (e1 w x y z) (e2 w x y z) (e3 w x y z) (e4 w x y z) := by
  rw [split_eq]
  norm_num [Finset.sum_range_succ,pair,e1,e2,e3,e4,h8]
  ring

set_option maxHeartbeats 800000 in
theorem eq9 (w x y z : ℝ) :
    432 * F 9 3 [w,x,y,z] =
      h9 (e1 w x y z) (e3 w x y z) (e4 w x y z) := by
  rw [split_eq]
  norm_num [Finset.sum_range_succ,pair,e1,e3,e4,h9]
  ring

theorem eq12 (w x y z : ℝ) :
    1296 * F 12 3 [w,x,y,z] = (e4 w x y z)^3 := by
  rw [split_eq]
  norm_num [Finset.sum_range_succ,pair,e4]
  ring

end KL.Quartic

#print axioms KL.Quartic.eq7
#print axioms KL.Quartic.eq8
#print axioms KL.Quartic.eq9
#print axioms KL.Quartic.eq12
end

/- ======== 45   KLQuarticData ======== -/

/-!
# Rational endpoints for the cubic truncation

All twelve strict coefficient inequalities are verified by exact
natural-number arithmetic. The separating bounds use the four identities.
-/

noncomputable section
namespace KL.Quartic
open NatCoeff

private def quad (r a b c d : ℕ) :=
  conv (entry r a) (triple r b c d)

private theorem quad_cast (r a b c d k : ℕ) :
    (quad r a b c d k:ℝ) = (r.factorial:ℝ)^4 * F k r [a,b,c,d] := by
  have h : ∀ i, (triple r b c d i:ℝ) =
      (r.factorial:ℝ)^3 * (gen r [b,c,d]).coeff i := triple_cast r b c d
  rw [F,gen_cons,quad,conv_cast (entry_cast r a) h]
  ring

def point4 (a b c d : ℕ) : List ℝ :=
  [(a:ℝ)/10000000000,(b:ℝ)/10000000000,(c:ℝ)/10000000000,(d:ℝ)/10000000000]

private theorem quad_lt {r a b c d i j l m k : ℕ}
    (h : quad r a b c d k < quad r i j l m k) :
    F k r (point4 a b c d) < F k r (point4 i j l m) := by
  have pt (p q s t : ℕ) : point4 p q s t = scale (1/10000000000) [p,q,s,t] := by
    simp [point4,scale,div_eq_mul_inv,mul_comm]
  rw [pt,pt,scale_F,scale_F]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have h' : (quad r a b c d k:ℝ) < quad r i j l m k := by exact_mod_cast h
  rw [quad_cast,quad_cast] at h'
  exact (mul_lt_mul_iff_right₀ (by positivity)).mp h'

def A := point4 65725970914 26076977622 4915612451 1186938180
def B := point4 114641613973 12534211970 5858244476 1187936383

set_option maxHeartbeats 2000000 in
private theorem int_comparisons : ∀ k : Fin 12,
    quad 3 65725970914 26076977622 4915612451 1186938180 (k.val+1) <
    quad 3 114641613973 12534211970 5858244476 1187936383 (k.val+1) := by
  decide +kernel

theorem strict_endpoints {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 12) :
    F k 3 A < F k 3 B := by
  apply quad_lt
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact int_comparisons ⟨k,by omega⟩

theorem gate7 : 9779 + 1/4 < 72 * F 7 3 A := by
  rw [A,point4,eq7]
  norm_num [h7,e1,e2,e3,e4]

theorem gate8 : 5083 < 144 * F 8 3 A ∧ 144 * F 8 3 B < 5083 + 1/10000 := by
  rw [A,B,point4,point4,eq8,eq8]
  norm_num [h8,e1,e2,e3,e4]

theorem gate9 : 2629 < 432 * F 9 3 A ∧ 432 * F 9 3 B < 2629 + 1/10000 := by
  rw [A,B,point4,point4,eq9,eq9]
  norm_num [h9,e1,e3,e4]

theorem gate12 : 1 < 1296 * F 12 3 A ∧ 1296 * F 12 3 B < 1 + 1/10000000 := by
  rw [A,B,point4,point4,eq12,eq12]
  norm_num [e4]

theorem positive_decreasing :
    (∀ x ∈ A, 0 < x) ∧ A.Pairwise (· > ·) ∧
    (∀ x ∈ B, 0 < x) ∧ B.Pairwise (· > ·) := by
  norm_num [A,B,point4,List.pairwise_cons]

end KL.Quartic

#print axioms KL.Quartic.strict_endpoints
#print axioms KL.Quartic.positive_decreasing
end

/- ======== 46   KLQuarticGate ======== -/

/-!
# No monotone path for the cubic truncation in dimension four

Even the full closed interval of coefficient constraints excludes the
level e₃ = 11. The paths in the conclusion may range over all real
quadruples, without an ordering or sign restriction on their coordinates.
-/

noncomputable section
namespace KL.Quartic
open List Set

private lemma bounds {a b d : ℝ}
    (h8lo : 5083 < h8 a b 11 d) (h8hi : h8 a b 11 d < 5083 + 1/10000)
    (h9lo : 2629 < h9 a 11 d) (h9hi : h9 a 11 d < 2629 + 1/10000)
    (h12lo : 1 < d^3) (h12hi : d^3 < 1 + 1/10000000) :
    h7 a b 11 d < 9779 + 1/4 := by
  have hd : 1 < d := by
    by_contra! h
    have hq : 0 ≤ d^2 + d + 1 := by linarith only [sq_nonneg (d + 1/2)]
    linarith only [h12lo,mul_nonneg (sub_nonneg.mpr h) hq]
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hd2 : d < d^2 := by linarith only [mul_lt_mul_of_pos_left hd hd0]
  have hd2hi : d^2 < 1 + 1/10000000 := by
    linarith only [h12hi,mul_lt_mul_of_pos_left hd (sq_pos_of_pos hd0)]
  unfold h9 at h9lo h9hi
  have ha0 : 0 < a := by
    by_contra! h
    linarith only [h9hi,mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg d)]
  have had : a < a*d := by linarith only [mul_lt_mul_of_pos_left hd ha0]
  have hadhi : a*d < 11 := by
    linarith only [h9lo,mul_lt_mul_of_pos_left hd2 ha0]
  have halo : 11 - 1/10000 < a := by
    linarith only [h9hi,had,hadhi,mul_lt_mul_of_pos_left hd2hi ha0]
  unfold h8 at h8lo h8hi
  have hblo : 23 - 1/10000 < b := by
    linarith only [h8lo,had,halo,hd2hi]
  have hbhi : b < 23 + 1/10000 := by
    linarith only [h8hi,hadhi,hd,hd2]
  have hb0 : 0 < b := by linarith only [hblo]
  have hsq : b^2 ≤ (23 + 1/10000 : ℝ)^2 :=
    pow_le_pow_left₀ hb0.le hbhi.le 2
  have hp : (11 - 1/10000) * (23 - 1/10000) ≤ a*d*b :=
    mul_le_mul (halo.trans had).le hblo.le (by norm_num) (mul_pos ha0 hd0).le
  unfold h7
  linarith only [hsq,hp,halo,hd]

theorem section_empty (w x y z : ℝ) (he : e3 w x y z = 11)
    (hc : ∀ k ∈ ({7,8,9,12} : Set ℕ),
      F k 3 A ≤ F k 3 [w,x,y,z] ∧ F k 3 [w,x,y,z] ≤ F k 3 B) : False := by
  have h7' := (hc 7 (by simp)).1
  obtain ⟨l8,u8⟩ := hc 8 (by simp)
  obtain ⟨l9,u9⟩ := hc 9 (by simp)
  obtain ⟨l12,u12⟩ := hc 12 (by simp)
  have he7 := eq7 w x y z
  have he8 := eq8 w x y z
  have he9 := eq9 w x y z
  have he12 := eq12 w x y z
  rw [he] at he7 he8 he9
  have h := bounds (a := e1 w x y z) (b := e2 w x y z) (d := e4 w x y z)
    (by linarith only [he8,l8,gate8.1]) (by linarith only [he8,u8,gate8.2])
    (by linarith only [he9,l9,gate9.1]) (by linarith only [he9,u9,gate9.2])
    (by linarith only [he12,l12,gate12.1]) (by linarith only [he12,u12,gate12.2])
  linarith only [h,he7,h7',gate7]

def third (v : Fin 4 → ℝ) := e3 (v 0) (v 1) (v 2) (v 3)

private def level : List ℝ → ℝ
  | [w,x,y,z] => e3 w x y z
  | _ => 0

private lemma ofFn_four (v : Fin 4 → ℝ) : ofFn v = [v 0,v 1,v 2,v 3] := by
  simp [List.ofFn_succ]

private lemma third_level (v : Fin 4 → ℝ) : third v = level (ofFn v) := by
  rw [ofFn_four]
  rfl

theorem no_curve (γ : ℝ → Fin 4 → ℝ)
    (hγ : ContinuousOn (fun t => third (γ t)) (Icc 0 1))
    (h0 : ofFn (γ 0) = A) (h1 : ofFn (γ 1) = B)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∀ k ∈ ({7,8,9,12} : Set ℕ),
      F k 3 A ≤ F k 3 (ofFn (γ t)) ∧ F k 3 (ofFn (γ t)) ≤ F k 3 B) : False := by
  have hi : (11:ℝ) ∈ Icc (third (γ 0)) (third (γ 1)) := by
    rw [third_level,third_level,h0,h1]
    norm_num [A,B,point4,level,e3]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hγ hi
  have hh := hc t ht
  rw [ofFn_four] at hh
  exact section_empty (γ t 0) (γ t 1) (γ t 2) (γ t 3) he hh

theorem fixed_three_no_path :
    (∀ k : ℕ, 1 ≤ k → k ≤ 12 → F k 3 A < F k 3 B) ∧
    ¬ ∃ γ : ℝ → Fin 4 → ℝ, ContinuousOn γ (Icc 0 1) ∧
      ofFn (γ 0) = A ∧ ofFn (γ 1) = B ∧
      (∀ k : ℕ, 3 ≤ k → k ≤ 12 → MonotoneOn (fun t => F k 3 (ofFn (γ t))) (Icc 0 1)) := by
  refine ⟨fun _ => strict_endpoints,?_⟩
  rintro ⟨γ,hγ,h0,h1,hm⟩
  have hγ' : ContinuousOn (fun t => third (γ t)) (Icc 0 1) := by
    have hh (i : Fin 4) : ContinuousOn (fun t => γ t i) (Icc 0 1) :=
      (continuous_apply i).comp_continuousOn hγ
    unfold third e3
    exact ((hh 0).mul (hh 1) |>.mul ((hh 2).add (hh 3))).add
      (((hh 0).add (hh 1)).mul ((hh 2).mul (hh 3)))
  apply no_curve γ hγ' h0 h1
  intro t ht k hk
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hk
  have h := hm k (by omega) (by omega)
  rw [← h0,← h1]
  exact ⟨h (left_mem_Icc.mpr zero_le_one) ht ht.1, h ht (right_mem_Icc.mpr zero_le_one) ht.2⟩

end KL.Quartic

#print axioms KL.Quartic.section_empty
#print axioms KL.Quartic.no_curve
#print axioms KL.Quartic.fixed_three_no_path
end

/- ======== 47   KLSectionCases ======== -/

/-!
# Disconnected coefficient intervals in every larger dimension
-/

noncomputable section
namespace KL.Section
open List Filter Topology Set

private lemma good_of_list {n : ℕ} {x : Vec n} {w : List ℝ} (he : ofFn x = w)
    (hp : ∀ u ∈ w, 0 < u) (hs : w.Pairwise (· > ·)) : Good x := by
  rw [← he] at hp hs
  exact ⟨fun i => hp _ (mem_ofFn.mpr ⟨i,rfl⟩), fun _ _ h => pairwise_ofFn.mp hs h⟩

private lemma rat_of_list {n : ℕ} {x : Vec n} (v : List ℚ)
    (he : ofFn x = v.map (fun q : ℚ => (q:ℝ))) : RatVec x := by
  intro i
  have hi : x i ∈ v.map (fun q : ℚ => (q:ℝ)) := by rw [← he]; exact mem_ofFn.mpr ⟨i,rfl⟩
  obtain ⟨q,_,eq⟩ := (List.mem_map (f := fun s : ℚ => (s:ℝ)) (l := v)).mp hi
  exact ⟨q,eq.symm⟩

private lemma three : Example 3 8 := by
  let x : Vec 3 := Fold.A.get
  let y : Vec 3 := Fold.B.get
  have hx : ofFn x = Fold.A := ofFn_get _
  have hy : ofFn y = Fold.B := ofFn_get _
  refine ⟨x,y,fun v => v 0,7,good_of_list hx ?_ ?_,good_of_list hy ?_ ?_,?_,?_,?_,
    continuous_apply 0,?_,?_,?_⟩
  · norm_num [Fold.A]
  · norm_num [Fold.A,pairwise_cons]
  · norm_num [Fold.B,Fold.factor]
  · norm_num [Fold.B,Fold.factor,pairwise_cons]
  · apply rat_of_list [5,4605371/1000000,8400000/4605371]
    rw [hx]
    norm_num [Fold.A]
  · apply rat_of_list [15/2,50993/20000,112000/50993*(1+1/1000000000)]
    rw [hy]
    norm_num [Fold.B,Fold.factor]
  · intro k hk hu
    rw [hx,hy]
    exact Fold.strict_endpoints hk hu
  · change (5:ℝ) < 7
    norm_num
  · change (7:ℝ) < 15/2
    norm_num
  intro z hz he
  have e : ofFn z = [7,z 1,z 2] := by
    simp [List.ofFn_succ,show z 0 = 7 from he]
  have hh := hz.2.2.2
  rw [hx,hy,e] at hh
  exact Fold.section_empty (hz.1 1) (hz.1 2) (hh 19 (by decide) (by decide)).2
    (hh 20 (by decide) (by decide)).1 (hh 24 (by decide) (by decide)).1
    (hh 24 (by decide) (by decide)).2

private lemma four : Example 4 3 := by
  let x : Vec 4 := Quartic.A.get
  let y : Vec 4 := Quartic.B.get
  have hx : ofFn x = Quartic.A := ofFn_get _
  have hy : ofFn y = Quartic.B := ofFn_get _
  obtain ⟨px,sx,py,sy⟩ := Quartic.positive_decreasing
  refine ⟨x,y,Quartic.third,11,good_of_list hx px sx,good_of_list hy py sy,?_,?_,?_,?_,?_,?_,?_⟩
  · apply rat_of_list [65725970914/10000000000,26076977622/10000000000,
      4915612451/10000000000,1186938180/10000000000]
    rw [hx]
    norm_num [Quartic.A,Quartic.point4]
  · apply rat_of_list [114641613973/10000000000,12534211970/10000000000,
      5858244476/10000000000,1187936383/10000000000]
    rw [hy]
    norm_num [Quartic.B,Quartic.point4]
  · intro k hk hu
    rw [hx,hy]
    exact Quartic.strict_endpoints hk hu
  · unfold Quartic.third Quartic.e3
    fun_prop
  · norm_num [Quartic.third,Quartic.e3,x,Quartic.A,Quartic.point4]
  · norm_num [Quartic.third,Quartic.e3,y,Quartic.B,Quartic.point4]
  intro z hz he
  apply Quartic.section_empty (z 0) (z 1) (z 2) (z 3) he
  intro k hk
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hk
  have h := hz.2.2.2 k (by omega) (by omega)
  rw [hx,hy,show ofFn z = [z 0,z 1,z 2,z 3] by simp [List.ofFn_succ]] at h
  exact h

theorem obstruction {n r : ℕ} (h : (r = 3 ∧ 4 ≤ n) ∨ (r = 8 ∧ 3 ≤ n)) :
    Example n r := by
  rcases h with ⟨rfl,hn⟩|⟨rfl,hn⟩
  · exact four.larger (by decide) (by decide) hn
  exact three.larger (by decide) (by decide) hn

theorem stable_obstruction {n r : ℕ} (h : (r = 3 ∧ 4 ≤ n) ∨ (r = 8 ∧ 3 ≤ n)) :
    ∃ x y : Fin n → ℝ, (∀ i, ∃ q : ℚ, x i = (q:ℝ)) ∧ (∀ i, ∃ q : ℚ, y i = (q:ℝ)) ∧
      ∀ᶠ p in 𝓝 (x,y), ((∀ i, 0 < p.1 i) ∧ StrictAnti p.1) ∧
        ((∀ i, 0 < p.2 i) ∧ StrictAnti p.2) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ n*r → F k r (ofFn p.1) < F k r (ofFn p.2)) ∧
        ¬ ∃ γ : ℝ → Fin n → ℝ, ContinuousOn γ (Icc 0 1) ∧ γ 0 = p.1 ∧ γ 1 = p.2 ∧
          (∀ t ∈ Icc (0:ℝ) 1, Antitone (γ t) ∧ ∀ i, 0 ≤ γ t i) ∧
          (∀ k : ℕ, r ≤ k → k ≤ n*r → MonotoneOn (fun t => F k r (ofFn (γ t))) (Icc 0 1)) :=
  (obstruction h).stable (by omega) (by omega)

end KL.Section

#print axioms KL.Section.obstruction
#print axioms KL.Section.stable_obstruction
end

/- ======== 48   KLDisconnected ======== -/

/-!
# Disconnectedness in the topological sense

The open neighborhood of each pair contains only pairs with
disconnected order intervals. There is no need to assume local path
connectedness of these intervals.
-/

noncomputable section
namespace KL.Section
open List Set Filter Topology

variable {n r : ℕ} {x y : Vec n}

def interval (r : ℕ) (x y : Vec n) : Set (Vec n) :=
  {z | (∀ i, 0 ≤ z i) ∧ Antitone z ∧
    ∀ k : ℕ, r ≤ k → k ≤ n*r →
      F k r (ofFn x) ≤ F k r (ofFn z) ∧ F k r (ofFn z) ≤ F k r (ofFn y)}

theorem disconnect (hn : 1 ≤ n) (hr : 1 ≤ r) (hx : Good x) (hy : Good y)
    (hs : Strict r x y) {T : Vec n → ℝ} {c : ℝ} (hT : Continuous T)
    (hl : T x < c) (hu : c < T y) (ha : Avoid r T c x y) :
    x ∈ interval r x y ∧ y ∈ interval r x y ∧ ¬ IsPreconnected (interval r x y) := by
  have h₁ : x ∈ interval r x y :=
    ⟨fun i => (hx.1 i).le,hx.2.antitone,
      fun k hk hk' => ⟨le_rfl,(hs k (hr.trans hk) hk').le⟩⟩
  have h₂ : y ∈ interval r x y :=
    ⟨fun i => (hy.1 i).le,hy.2.antitone,
      fun k hk hk' => ⟨(hs k (hr.trans hk) hk').le,le_rfl⟩⟩
  refine ⟨h₁,h₂,?_⟩
  intro h
  obtain ⟨z,hz,he⟩ := h.intermediate_value h₁ h₂ hT.continuousOn
    (show c ∈ Icc (T x) (T y) from ⟨hl.le,hu.le⟩)
  have hs' := (mass_comparison (nn_vector hz.1) (nn_vector h₂.1) hr le_rfl).mp
    (hz.2.2 r le_rfl (Nat.le_mul_of_pos_left _ hn)).2
  exact ha z ⟨hz.1,hz.2.1,hs',hz.2.2⟩ he

theorem Example.disconnected (hn : 1 ≤ n) (hr : 1 ≤ r) (e : Example n r) :
    ∃ x y : Vec n, RatVec x ∧ RatVec y ∧
      ∀ᶠ p in 𝓝 (x,y), Good p.1 ∧ Good p.2 ∧ Strict r p.1 p.2 ∧
        p.1 ∈ interval r p.1 p.2 ∧ p.2 ∈ interval r p.1 p.2 ∧
        ¬ IsPreconnected (interval r p.1 p.2) := by
  obtain ⟨x,y,T,c,hx,hy,rx,ry,hs,hT,hl,hu,ha⟩ := e
  refine ⟨x,y,rx,ry,?_⟩
  have h₁ : ∀ᶠ p in 𝓝 (x,y), Good p.1 :=
    (good_open n |>.preimage continuous_fst).mem_nhds hx
  have h₂ : ∀ᶠ p in 𝓝 (x,y), Good p.2 :=
    (good_open n |>.preimage continuous_snd).mem_nhds hy
  have h₃ : ∀ᶠ p in 𝓝 (x,y), Strict r p.1 p.2 := (strict_open n hr).mem_nhds hs
  have h₄ : ∀ᶠ p in 𝓝 (x,y), T p.1 < c :=
    (isOpen_lt (hT.comp continuous_fst) continuous_const).mem_nhds hl
  have h₅ : ∀ᶠ p in 𝓝 (x,y), c < T p.2 :=
    (isOpen_lt continuous_const (hT.comp continuous_snd)).mem_nhds hu
  have h₆ : ∀ᶠ p in 𝓝 (x,y), Avoid r T c p.1 p.2 := (avoid_open hr hT c).mem_nhds ha
  filter_upwards [h₁,h₂,h₃,h₄,h₅,h₆] with p a b d l u g
  exact ⟨a,b,d,disconnect hn hr a b d hT l u g⟩

theorem disconnected_intervals {n r : ℕ} (h : (r = 3 ∧ 4 ≤ n) ∨ (r = 8 ∧ 3 ≤ n)) :
    ∃ x y : Fin n → ℝ, (∀ i, ∃ q : ℚ, x i = (q:ℝ)) ∧ (∀ i, ∃ q : ℚ, y i = (q:ℝ)) ∧
      ∀ᶠ p in 𝓝 (x,y), ((∀ i, 0 < p.1 i) ∧ StrictAnti p.1) ∧
        ((∀ i, 0 < p.2 i) ∧ StrictAnti p.2) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ n*r → F k r (ofFn p.1) < F k r (ofFn p.2)) ∧
        p.1 ∈ interval r p.1 p.2 ∧ p.2 ∈ interval r p.1 p.2 ∧
        ¬ IsPreconnected (interval r p.1 p.2) :=
  (obstruction h).disconnected (by omega) (by omega)

end KL.Section

#print axioms KL.Section.Example.disconnected
#print axioms KL.Section.disconnected_intervals
end

/- ======== 49   KLThirteen ======== -/

/-!
# A strict obstruction at the thirteenth truncation

The two triples satisfy all thirty-nine strict coefficient comparisons.
The level where the largest coordinate is 17/2 is disjoint from their
coefficient interval. This remains true for an open family of endpoint
pairs and gives obstructions in each larger dimension.
-/

noncomputable section
namespace KL.Thirteen
open NatCoeff List Section Filter Topology Set

def factor : ℝ := 1 + 1/1000000000
def A : List ℝ := [7,609781/100000,4250000/4268467]
def B : List ℝ := [12,34593/10000,106250/103779*factor]
def Z : List ℝ := [17/2,5,1]
def W : List ℝ := [17/2,5*factor,1]

private def D : ℕ := 6815034412200000000
private lemma Dpos : 0 < D := by decide

private lemma eqA : A = point D 47705240885400000000 41556784989057282000
    6785550000000000000 := by norm_num [A,point,D]
private lemma eqB : B = point D 81780412946400000000 23575248542123460000
    6977301833900378750 := by norm_num [B,point,D,factor]
private lemma eqZ : Z = point D 57927792503700000000 34075172061000000000
    6815034412200000000 := by norm_num [Z,point,D]
private lemma eqW : W = point D 57927792503700000000 34075172095075172061
    6815034412200000000 := by norm_num [W,point,D,factor]

set_option maxHeartbeats 4000000 in
private theorem int_comparisons : ∀ k : Fin 39,
    triple 13 47705240885400000000 41556784989057282000 6785550000000000000 (k.val+1) <
    triple 13 81780412946400000000 23575248542123460000 6977301833900378750 (k.val+1) := by
  decide +kernel

theorem strict_endpoints {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 39) :
    F k 13 A < F k 13 B := by
  rw [eqA,eqB]
  apply triple_lt Dpos
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact int_comparisons ⟨k,by omega⟩

theorem section32 : F 32 13 W < F 32 13 A := by
  rw [eqW,eqA]
  apply triple_lt Dpos
  decide +kernel

theorem section33 : F 33 13 B < F 33 13 Z := by
  rw [eqB,eqZ]
  apply triple_lt Dpos
  decide +kernel

private theorem compare {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b ≤ c+d) (hp : a*b ≤ c*d) (k : ℕ) :
    F k 13 [17/2,a,b] ≤ F k 13 [17/2,c,d] := by
  have h : L [a,b] [c,d] := (L_pair_iff (by simp [ha,hb]) (by simp [hc,hd]) rfl rfl).mpr
    ⟨by simpa using hs,by simpa using hp⟩
  have h' : L [17/2,a,b] [17/2,c,d] := by
    intro t ht
    rw [psi_cons,psi_cons]
    exact add_le_add le_rfl (h t ht)
  exact FOrder_of_L (by norm_num [ha,hb]) (by norm_num [hc,hd]) h' 13 (by decide) k

theorem section_empty {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h32 : F 32 13 A ≤ F 32 13 [17/2,u,v])
    (h33 : F 33 13 [17/2,u,v] ≤ F 33 13 B)
    (h39 : F 39 13 A ≤ F 39 13 [17/2,u,v])
    (h39' : F 39 13 [17/2,u,v] ≤ F 39 13 B) : False := by
  have hn : NN [17/2,u,v] := by norm_num [hu,hv]
  have hlo := (top_comparison (n := 3) (r := 13)
    (show NN A by norm_num [A]) hn rfl rfl (by decide)).mp h39
  have hhi := (top_comparison (n := 3) (r := 13) hn
    (show NN B by norm_num [B,factor]) rfl rfl (by decide)).mp h39'
  norm_num [A,B,factor] at hlo hhi
  rcases le_or_gt (u+v) 6 with h|h
  · have hw : F 32 13 [17/2,u,v] ≤ F 32 13 W :=
      compare hu hv (by norm_num [factor]) (by norm_num)
        (by unfold factor; linarith only [h]) (by unfold factor; linarith only [hhi]) _
    exact section32.not_ge (h32.trans hw)
  have hz : F 33 13 Z ≤ F 33 13 [17/2,u,v] :=
    compare (by norm_num) (by norm_num) hu hv (by linarith only [h]) (by linarith only [hlo]) _
  exact section33.not_ge (hz.trans h33)

private lemma good_triple {x : Vec 3} {w : List ℝ} (he : ofFn x = w)
    (hp : ∀ u ∈ w, 0 < u) (hs : w.Pairwise (· > ·)) : Good x := by
  rw [← he] at hp hs
  exact ⟨fun i => hp _ (mem_ofFn.mpr ⟨i,rfl⟩),fun _ _ h => pairwise_ofFn.mp hs h⟩

private lemma rat_triple {x : Vec 3} (v : List ℚ)
    (he : ofFn x = v.map (fun q : ℚ => (q:ℝ))) : RatVec x := by
  intro i
  have hi : x i ∈ v.map (fun q : ℚ => (q:ℝ)) := by rw [← he]; exact mem_ofFn.mpr ⟨i,rfl⟩
  obtain ⟨q,_,eq⟩ := (List.mem_map (f := fun s : ℚ => (s:ℝ)) (l := v)).mp hi
  exact ⟨q,eq.symm⟩

theorem obstruction_three : Example 3 13 := by
  let x : Vec 3 := A.get
  let y : Vec 3 := B.get
  have hx : ofFn x = A := ofFn_get _
  have hy : ofFn y = B := ofFn_get _
  refine ⟨x,y,fun v => v 0,17/2,good_triple hx ?_ ?_,good_triple hy ?_ ?_,?_,?_,?_,
    continuous_apply 0,?_,?_,?_⟩
  · norm_num [A]
  · norm_num [A,pairwise_cons]
  · norm_num [B,factor]
  · norm_num [B,factor,pairwise_cons]
  · apply rat_triple [7,609781/100000,4250000/4268467]
    rw [hx]
    norm_num [A]
  · apply rat_triple [12,34593/10000,106250/103779*(1+1/1000000000)]
    rw [hy]
    norm_num [B,factor]
  · intro k hk hu
    rw [hx,hy]
    exact strict_endpoints hk hu
  · change (7:ℝ) < 17/2
    norm_num
  · change (17/2:ℝ) < 12
    norm_num
  intro z hz he
  have e : ofFn z = [17/2,z 1,z 2] := by
    simp [List.ofFn_succ,show z 0 = 17/2 from he]
  have hh := hz.2.2.2
  rw [hx,hy,e] at hh
  exact section_empty (hz.1 1) (hz.1 2) (hh 32 (by decide) (by decide)).1
    (hh 33 (by decide) (by decide)).2 (hh 39 (by decide) (by decide)).1
    (hh 39 (by decide) (by decide)).2

theorem obstruction {n : ℕ} (hn : 3 ≤ n) : Example n 13 :=
  obstruction_three.larger (by decide) (by decide) hn

theorem stable_obstruction {n : ℕ} (hn : 3 ≤ n) :
    ∃ x y : Vec n, RatVec x ∧ RatVec y ∧
      ∀ᶠ p in 𝓝 (x,y), Good p.1 ∧ Good p.2 ∧ Strict 13 p.1 p.2 ∧ ¬ Path 13 p.1 p.2 :=
  (obstruction hn).stable (by omega) (by decide)

end KL.Thirteen

#print axioms KL.Thirteen.strict_endpoints
#print axioms KL.Thirteen.section_empty
#print axioms KL.Thirteen.obstruction
#print axioms KL.Thirteen.stable_obstruction
end

/- ======== 50   KLFixedCuts ======== -/

/-!
# Three truncations with disconnected intervals
-/

noncomputable section
namespace KL.Section
open List Set Filter Topology

theorem all_obstructions {n r : ℕ}
    (h : (r = 3 ∧ 4 ≤ n) ∨ (r = 8 ∧ 3 ≤ n) ∨ (r = 13 ∧ 3 ≤ n)) : Example n r := by
  rcases h with h|h|⟨rfl,h⟩
  · exact obstruction (.inl h)
  · exact obstruction (.inr h)
  exact Thirteen.obstruction h

/-- Rational centers of open sets of pairs of strictly decreasing positive
vectors with strict comparison in every nonconstant degree. The order
interval contains both endpoints and is disconnected. -/
theorem fixed_disconnected {n r : ℕ}
    (h : (r = 3 ∧ 4 ≤ n) ∨ (r = 8 ∧ 3 ≤ n) ∨ (r = 13 ∧ 3 ≤ n)) :
    ∃ x y : Fin n → ℝ, (∀ i, ∃ q : ℚ, x i = (q:ℝ)) ∧ (∀ i, ∃ q : ℚ, y i = (q:ℝ)) ∧
      ∀ᶠ p in 𝓝 (x,y), ((∀ i, 0 < p.1 i) ∧ StrictAnti p.1) ∧
        ((∀ i, 0 < p.2 i) ∧ StrictAnti p.2) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ n*r → F k r (ofFn p.1) < F k r (ofFn p.2)) ∧
        p.1 ∈ interval r p.1 p.2 ∧ p.2 ∈ interval r p.1 p.2 ∧
        ¬ IsPreconnected (interval r p.1 p.2) :=
  (all_obstructions h).disconnected (by omega) (by omega)

theorem fixed_no_path {n r : ℕ}
    (h : (r = 3 ∧ 4 ≤ n) ∨ (r = 8 ∧ 3 ≤ n) ∨ (r = 13 ∧ 3 ≤ n)) :
    ∃ x y : Fin n → ℝ, (∀ i, ∃ q : ℚ, x i = (q:ℝ)) ∧ (∀ i, ∃ q : ℚ, y i = (q:ℝ)) ∧
      ∀ᶠ p in 𝓝 (x,y), ((∀ i, 0 < p.1 i) ∧ StrictAnti p.1) ∧
        ((∀ i, 0 < p.2 i) ∧ StrictAnti p.2) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ n*r → F k r (ofFn p.1) < F k r (ofFn p.2)) ∧
        ¬ ∃ γ : ℝ → Fin n → ℝ, ContinuousOn γ (Icc 0 1) ∧ γ 0 = p.1 ∧ γ 1 = p.2 ∧
          (∀ t ∈ Icc (0:ℝ) 1, Antitone (γ t) ∧ ∀ i, 0 ≤ γ t i) ∧
          (∀ k : ℕ, r ≤ k → k ≤ n*r → MonotoneOn (fun t => F k r (ofFn (γ t))) (Icc 0 1)) :=
  (all_obstructions h).stable (by omega) (by omega)

end KL.Section

#print axioms KL.Section.fixed_disconnected
#print axioms KL.Section.fixed_no_path
end
