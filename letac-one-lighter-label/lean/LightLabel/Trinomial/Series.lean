/- Adapted from Alessandro Baravelli, The Unfair 0–1 Polynomial Conjecture for Trinomial Factors.
   Apache-2.0. Imports relocated and code ported to Lean 4.36.0 by twinheterodox.
   https://github.com/esonde/unfair-polynomials-conjecture/blob/eb51634eb8a76db0957e257427493915fb85d206/lean/v3/Trinomial/Series.lean -/
module

public import LightLabel.Trinomial.Columns
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

@[expose] public section

/-! # The substitution X^t / (1 + X^m) and its low coefficients -/

noncomputable section
namespace Trinomial.Series

open PowerSeries

/-- View an integer polynomial as a real formal power series. -/
def series : Polynomial ℤ →+* ℝ⟦X⟧ :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (Int.castRingHom ℝ))

def binom (m : ℕ) : ℝ⟦X⟧ := 1 + X^m

theorem cancel {m : ℕ} (hm : 0 < m) : binom m * (binom m)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [binom, zero_pow hm.ne'])

theorem valid (m : ℕ) {t : ℕ} (ht : 0 < t) :
    HasSubst ((X : ℝ⟦X⟧)^t * (binom m)⁻¹) :=
  HasSubst.of_constantCoeff_zero' (by simp [zero_pow ht.ne'])

/-- Substitution by X^t/U as a ring homomorphism. -/
def subAt (m : ℕ) {t : ℕ} (ht : 0 < t) : ℝ⟦X⟧ →+* ℝ⟦X⟧ :=
  (substAlgHom (R := ℝ) (valid m ht)).toRingHom

theorem subAt_X (m : ℕ) {t : ℕ} (ht : 0 < t) :
    subAt m ht X = X^t * (binom m)⁻¹ := by
  change (substAlgHom (R := ℝ) (valid m ht)) X = _
  rw [coe_substAlgHom, subst_X (valid m ht)]

theorem subAt_C (m : ℕ) {t : ℕ} (ht : 0 < t) (a : ℝ) :
    subAt m ht (C a) = C a := by
  change (substAlgHom (R := ℝ) (valid m ht)) (C a) = _
  rw [coe_substAlgHom, subst_C]
  rfl

/-- The coefficient of X^n, extended by zero to negative integers. -/
def atZ (A : ℝ⟦X⟧) (n : ℤ) : ℝ := if 0 ≤ n then coeff n.toNat A else 0

theorem neg (A : ℝ⟦X⟧) {n : ℤ} (h : n < 0) : atZ A n = 0 := by
  simp [atZ, not_le_of_gt h]

theorem add (A B : ℝ⟦X⟧) (n : ℤ) : atZ (A+B) n = atZ A n + atZ B n := by
  unfold atZ; split <;> simp

theorem sub (A B : ℝ⟦X⟧) (n : ℤ) : atZ (A-B) n = atZ A n - atZ B n := by
  unfold atZ; split <;> simp

theorem scale (a : ℝ) (A : ℝ⟦X⟧) (n : ℤ) : atZ (C a * A) n = a * atZ A n := by
  unfold atZ; split <;> simp [coeff_C_mul]

theorem shift (A : ℝ⟦X⟧) (t : ℕ) (n : ℤ) : atZ (X^t * A) n = atZ A (n-t) := by
  simp only [atZ, coeff_X_pow_mul']
  split_ifs <;> first | rfl | (congr 2; omega)

theorem integer (P : Polynomial ℤ) (n : ℤ) : atZ (series P) n = (coeffZ P n : ℤ) := by
  simp only [atZ, coeffZ]
  split
  · change coeff _ (P.map (Int.castRingHom ℝ) : ℝ⟦X⟧) = _
    rw [Polynomial.coeff_coe, Polynomial.coeff_map]
    rfl
  · simp

/-- Coefficient multiplier U^(e-i) P for e equal to zero or one. -/
def layer (P : Polynomial ℤ) (m : ℕ) (e : ℤ) (i : ℕ) :=
  (1 + C (e : ℝ) * X^m) * series P * ((binom m)⁻¹)^i

theorem layer_step (P : Polynomial ℤ) {m : ℕ} (hm : 0 < m) (e : ℤ) (i : ℕ) (n : ℤ) :
    atZ (layer P m e i) n = atZ (layer P m e (i+1)) n + atZ (layer P m e (i+1)) (n-m) := by
  have he : binom m * layer P m e (i+1) = layer P m e i := by
    unfold layer
    rw [pow_succ', mul_left_comm, ← mul_assoc (binom m), cancel hm, one_mul]
  rw [← he, binom, add_mul, one_mul, add, shift]

theorem low (P : Polynomial ℤ) {m : ℕ} (hm : 0 < m) (e : ℤ) (i : ℕ) {n : ℤ}
    (hn : n < m) : atZ (layer P m e i) n = (coeffZ P n : ℤ) := by
  induction i with
  | zero =>
    rw [layer, pow_zero, mul_one, add_mul, one_mul, mul_assoc, add, scale, shift,
      neg _ (by omega : n-(m : ℤ) < 0), mul_zero, add_zero, integer]
  | succ i ih =>
    rw [layer_step _ hm, neg _ (by omega : n-(m : ℤ) < 0), add_zero] at ih
    exact ih

theorem at_m {P : Polynomial ℤ} {m : ℕ} (hm : 0 < m) (e : ℤ) (i : ℕ)
    (h0 : coeffZ P 0 = 1) (hm' : coeffZ P m = 1) :
    atZ (layer P m e i) m = 1 + (e : ℝ) - i := by
  induction i with
  | zero =>
    rw [layer, pow_zero, mul_one, add_mul, one_mul, mul_assoc, add, scale, shift,
      sub_self, integer, integer, hm', h0]
    simp
  | succ i ih =>
    rw [layer_step _ hm, sub_self, low _ hm _ _ (by omega : (0 : ℤ) < m), h0] at ih
    push_cast at ih ⊢
    linarith

end Trinomial.Series
