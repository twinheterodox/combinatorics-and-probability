/- Adapted from Alessandro Baravelli, The Unfair 0–1 Polynomial Conjecture for Trinomial Factors.
   Apache-2.0. Imports relocated and code ported to Lean 4.36.0 by twinheterodox.
   https://github.com/esonde/unfair-polynomials-conjecture/blob/eb51634eb8a76db0957e257427493915fb85d206/lean/v3/Trinomial/Expansion.lean -/
module

public import LightLabel.Trinomial.Series

@[expose] public section

/-! # The difference of the two adjusted products (§3) -/

noncomputable section
namespace Trinomial.Series

open PowerSeries

/-- The coefficients λ_i, λ_(i+1), ... reindexed from zero. -/
def fromIndex (lam : ℕ → ℝ) (i : ℕ) : ℝ⟦X⟧ := mk fun j => lam (i+j)

/-- Contribution of the terms with index ≥ i, after shifting the degree by i*t. -/
def entry (P : Polynomial ℤ) (m : ℕ) {t : ℕ} (ht : 0 < t)
    (e : ℤ) (i : ℕ) (lam : ℕ → ℝ) :=
  atZ (layer P m e i * subAt m ht (fromIndex lam i))

variable {m t : ℕ} {P : Polynomial ℤ} {ht : 0 < t} {e : ℤ} {i : ℕ} {lam : ℕ → ℝ}

theorem entry_neg {n : ℤ} (hn : n < 0) : entry P m ht e i lam n = 0 := neg _ hn

/-- Separate λ_i U^(e-i) P from the terms of higher index. -/
theorem peel (P : Polynomial ℤ) (m : ℕ) (ht : 0 < t) (e : ℤ) (i : ℕ) (lam : ℕ → ℝ)
    (n : ℤ) : entry P m ht e i lam n =
      lam i * atZ (layer P m e i) n + entry P m ht e (i+1) lam (n-t) := by
  have split : fromIndex lam i = X * fromIndex lam (i+1) + C (lam i) := by
    simpa only [fromIndex, coeff_mk, constantCoeff_mk, Nat.add_zero, Nat.add_assoc,
      Nat.add_comm 1] using (fromIndex lam i).eq_X_mul_shift_add_const
  have hs : subAt m ht (fromIndex lam i) =
      X^t * (binom m)⁻¹ * subAt m ht (fromIndex lam (i+1)) + C (lam i) := by
    rw [split, map_add, map_mul, subAt_X, subAt_C]
  have he : layer P m e i * subAt m ht (fromIndex lam i) =
      C (lam i) * layer P m e i +
      X^t * (layer P m e (i+1) * subAt m ht (fromIndex lam (i+1))) := by
    rw [hs]
    unfold layer
    rw [pow_succ]
    ring
  unfold entry
  rw [he, add, scale, shift]

theorem entry_low (hm : 0 < m) (P : Polynomial ℤ) (ht : 0 < t) (e : ℤ)
    (i : ℕ) (lam : ℕ → ℝ) {n : ℤ} (hn : n < m) (htn : n < t) :
    entry P m ht e i lam n = lam i * (coeffZ P n : ℤ) := by
  rw [peel, low _ hm _ _ hn, entry_neg (by omega), add_zero]

/-- At every degree s - l r the C-side term vanishes, regardless of
the remaining coefficients. Each further substitution only increases l. -/
theorem gap {r s d : ℕ} (hr : 0 < r)
    (rows : Rows (coeffZ P) r s d) (hp : IsBinary P) (e : ℤ) (i l : ℕ) (lam : ℕ → ℝ) :
    entry P (r+s) hr e i lam (s-l*r) = 0 := by
  have holes (j : ℕ) : coeffZ P (s-j*r) = 0 := by
    induction j with
    | zero => simpa using rows.gap
    | succ j ih =>
      have h := rows.step (s-j*r)
      have := mul_nonneg (show (0 : ℤ) ≤ j by omega) (show (0 : ℤ) ≤ r by omega)
      rw [ih, coeffZ_of_neg P (show (s : ℤ)-j*r-(r+s) < 0 by omega), add_zero] at h
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      exact le_antisymm h (hp.bounds _).1
  suffices ∀ b : ℕ, ∀ j : ℕ, (s : ℤ)-j*r < b → ∀ i, entry P (r+s) hr e i lam (s-j*r) = 0 by
    have hl := mul_nonneg (show (0 : ℤ) ≤ l by omega) (show (0 : ℤ) ≤ r by omega)
    exact this (s+1) l (by omega) i
  intro b
  induction b with
  | zero => intro j hj i; exact entry_neg (by omega)
  | succ b ih =>
    intro j hj i
    have := mul_nonneg (show (0 : ℤ) ≤ j by omega) (show (0 : ℤ) ≤ r by omega)
    have hm : 0 < r+s := by omega
    rw [peel, low _ hm _ _ (by omega), holes, Int.cast_zero, mul_zero, zero_add,
      show (s : ℤ)-j*r-r = s-(↑(j+1 : ℕ) : ℤ)*r by push_cast; ring]
    exact ih (j+1) (by push_cast; rw [add_mul, one_mul]; omega) _

/-- The factor left to compare with F. -/
def linear (e : ℤ) : ℝ⟦X⟧ := 1 - C (e : ℝ) * X

theorem adjusted (hm : 0 < m) (ht : 0 < t) (P : Polynomial ℤ)
    (he : e = 0 ∨ e = 1) (n : ℤ) :
    atZ ((1+C (e : ℝ)*X^m) * series P * subAt m ht (linear e)) n =
      (adjust (coeffZ P) m t e n : ℤ) := by
  unfold linear
  rw [map_sub, map_one, map_mul, subAt_C, subAt_X]
  rcases he with rfl | rfl
  · simp [adjust, integer]
  · simp only [Int.cast_one, map_one, one_mul]
    rw [show (1+X^m) * series P * (1-X^t*(binom m)⁻¹) =
        series P + X^m * series P - X^t * series P by
      change binom m * _ * _ = _
      rw [mul_sub, mul_one, show binom m * series P * (X^t*(binom m)⁻¹) =
        X^t * series P * (binom m * (binom m)⁻¹) by ring, cancel hm, mul_one, binom,
        add_mul, one_mul]]
    rw [sub, add, shift, shift, integer, integer, integer, adjust]
    push_cast
    ring

theorem extracted (P : Polynomial ℤ) (m : ℕ) (ht : 0 < t) (e : ℤ) (k : ℕ)
    (lam : ℕ → ℝ) (n : ℤ) :
    atZ ((1+C (e : ℝ)*X^m) * series P * subAt m ht (X^k * fromIndex lam k)) n =
      entry P m ht e k lam (n-k*t) := by
  rw [map_mul, map_pow, subAt_X, mul_pow, ← pow_mul, Nat.mul_comm t k]
  unfold entry layer
  rw [show (1+C (e : ℝ)*X^m) * series P *
        (X^(k*t) * ((binom m)⁻¹)^k * subAt m ht (fromIndex lam k)) =
      X^(k*t) * ((1+C (e : ℝ)*X^m) * series P * ((binom m)⁻¹)^k *
        subAt m ht (fromIndex lam k)) by ring,
    shift, Nat.cast_mul]

/-- Coefficient form of the expansion of D in §3, starting with λ_k. -/
theorem difference_eq {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {J : Polynomial ℤ}
    (he : e = 0 ∨ e = 1) {F : ℝ⟦X⟧}
    (h : series P * subAt (r+s) hr F = series J * subAt (r+s) hs F)
    {k : ℕ} (hexp : linear e - F = X^k * fromIndex lam k) (n : ℤ) :
    (difference (coeffZ P) (coeffZ J) r s e n : ℤ) =
      (entry J (r+s) hs e k lam (n-k*s) - entry P (r+s) hr e k lam (n-k*r) : ℝ) := by
  have hm : 0 < r+s := by omega
  unfold difference
  rw [← Nat.cast_add, Int.cast_sub, ← adjusted hm hs J he, ← adjusted hm hr P he,
    ← sub, ← extracted, ← extracted, ← sub, ← hexp, map_sub, map_sub]
  congr 1
  rw [mul_sub, mul_sub, mul_assoc _ (series P) (subAt _ _ F), h,
    mul_assoc _ (series J) (subAt _ _ F)]
  ring

end Trinomial.Series
