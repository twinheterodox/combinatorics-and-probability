/- Adapted from Alessandro Baravelli, The Unfair 0–1 Polynomial Conjecture for Trinomial Factors.
   Apache-2.0. Imports relocated and code ported to Lean 4.36.0 by twinheterodox.
   https://github.com/esonde/unfair-polynomials-conjecture/blob/eb51634eb8a76db0957e257427493915fb85d206/lean/v3/Trinomial/Reciprocal.lean -/
module

public import LightLabel.Trinomial.Rigidity

@[expose] public section

/-! # Applying rigidity to the reciprocal of G -/

noncomputable section
namespace Trinomial.Series

open Finset PowerSeries

/-- Write the reversed minimal polynomial as a power series. -/
def G (d : ℕ) (g : ℕ → ℤ) : ℝ⟦X⟧ :=
  ∑ i ∈ range (d+1), C (g i : ℝ) * X^i

theorem coeff_G {d i : ℕ} (g : ℕ → ℤ) (hi : i ≤ d) :
    coeff i (G d g) = (g i : ℝ) := by
  simp only [G, map_sum, coeff_C_mul_X_pow, sum_ite_eq, mem_range,
    ite_eq_left (Nat.lt_succ_of_le hi)]

private theorem series_C (z : ℤ) : series (Polynomial.C z) = C (z : ℝ) := by
  change ((Polynomial.C z).map (Int.castRingHom ℝ) : ℝ⟦X⟧) = _
  rw [Polynomial.map_C, Polynomial.coe_C]
  rfl

private theorem series_X : series Polynomial.X = X := by
  change ((Polynomial.X.map (Int.castRingHom ℝ)) : ℝ⟦X⟧) = _
  rw [Polynomial.map_X, Polynomial.coe_X]

/-- The homogeneous expression constructed over the integers is U^d G(X^t/U). -/
theorem homogeneous {m t : ℕ} (hm : 0 < m) (ht : 0 < t) (d : ℕ) (g : ℕ → ℤ) :
    series (normFactor m t d g) = binom m ^ d * subAt m ht (G d g) := by
  have hU : series (U m) = binom m := by rw [U, map_add, map_one, map_pow, series_X]; rfl
  rw [normFactor, map_sum, G, map_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : binom m ^ d * ((binom m)⁻¹)^i = binom m ^ (d-i) := by
    conv => lhs; lhs; rw [← Nat.sub_add_cancel hi', pow_add]
    rw [mul_assoc, ← mul_pow, cancel hm, one_pow, mul_one]
  rw [map_mul, series_C, map_mul, map_pow, map_pow, series_X, hU,
    map_mul, subAt_C, map_pow, subAt_X, mul_pow, ← pow_mul, Nat.mul_comm t i, ← he]
  ring

private theorem recover {d : ℕ} {g : ℕ → ℤ} (hg : g 0 = 1) {e : ℤ}
    (he : e = 0 ∨ e = 1) (h : X^d ∣ linear e * G d g - 1) :
    ∀ i, 1 ≤ i → i < d → g i = e := by
  intro i hi hu
  induction i with
  | zero => omega
  | succ i ih =>
    have hz := X_pow_dvd_iff.mp h (i+1) hu
    rw [linear, sub_mul, one_mul, mul_assoc, map_sub, map_sub, coeff_C_mul, coeff_succ_X_mul,
      coeff_G _ hu.le, coeff_G _ (by omega), coeff_one, ite_eq_right (Nat.succ_ne_zero i),
      sub_zero, sub_eq_zero, ← Int.cast_mul, Int.cast_inj] at hz
    rw [hz]
    by_cases h0 : i = 0
    · rw [h0, hg, mul_one]
    rw [ih (by omega) (by omega)]
    rcases he with h|h <;> simp [h]

/-- For the original and reflected factors apply Lemma 2 with F = 1/G.
Multiplying the resulting congruence by G determines each coefficient below d. -/
theorem intermediate {r s d : ℕ} (hr : 0 < r) (hs : r < s)
    {g : ℕ → ℤ} (hg : g 0 = 1) {H P J : Polynomial ℤ}
    (prod : P = normFactor (r+s) r d g * H) (revprod : J = normFactor (r+s) s d g * H)
    (hp : IsBinary P) (hj : IsBinary J) (rows : Rows (coeffZ P) r s d) :
    let e := 1-coeffZ J r
    (e = 0 ∨ e = 1) ∧ ∀ i, 1 ≤ i → i < d → g i = e := by
  have h0 : constantCoeff (G d g) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_G _ (Nat.zero_le _), hg, Int.cast_one]
  have hne : constantCoeff (G d g) ≠ 0 := by simp [h0]
  have hf : constantCoeff (G d g)⁻¹ = 1 := by rw [constantCoeff_inv, h0, inv_one]
  have same {t : ℕ} (ht : 0 < t) :
      series (normFactor (r+s) t d g * H) * subAt (r+s) ht (G d g)⁻¹ =
        binom (r+s) ^ d * series H := by
    rw [map_mul, homogeneous (by omega) ht, mul_right_comm _ (series H),
      mul_assoc (binom (r+s) ^ d),
      ← map_mul, PowerSeries.mul_inv_cancel _ hne, map_one, mul_one]
  have h := rigidity hr hs hp hj rows hf (by
    rw [prod, revprod, same hr, same (hr.trans hs)])
  have he : 1-coeffZ J r = 0 ∨ 1-coeffZ J r = 1 := by
    rcases hj.coeffZ r with e|e <;> omega
  refine ⟨he, recover hg he ?_⟩
  have h' := dvd_mul_of_dvd_left h (G d g)
  rw [sub_mul, PowerSeries.inv_mul_cancel _ hne] at h'
  exact h'

end Trinomial.Series
