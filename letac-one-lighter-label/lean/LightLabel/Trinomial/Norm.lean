/- Adapted from Alessandro Baravelli, The Unfair 0–1 Polynomial Conjecture for Trinomial Factors.
   Apache-2.0. Imports relocated and code ported to Lean 4.36.0 by twinheterodox.
   https://github.com/esonde/unfair-polynomials-conjecture/blob/eb51634eb8a76db0957e257427493915fb85d206/lean/v3/Trinomial/Norm.lean -/
module

public import LightLabel.Trinomial.Support

@[expose] public section

/-! # The norm obstruction before the rigidity lemma (§2) -/

noncomputable section
namespace Trinomial

open Polynomial Finset

/-- For e = 1, the alternating powers start at -a and the map y ↦ -a(1+y)
keeps them in [-a,0). For e = 0 only the leading power remains. -/
private theorem short_sum {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {e : ℤ} (he : e = 0 ∨ e = 1) (n : ℕ) :
    let x := (-a)^(n+1) + e * ∑ i ∈ range n, (-a)^(i+1)
    x ≠ 0 ∧ |x| ≤ a := by
  rcases he with rfl | rfl
  · simp only [Int.cast_zero, zero_mul, add_zero, abs_pow, abs_neg, abs_of_pos ha]
    exact ⟨pow_ne_zero _ (neg_ne_zero.mpr ha.ne'), pow_le_of_le_one ha.le ha'.le (by omega)⟩
  let S (h : ℕ) := (-a)^(h+1) + ∑ i ∈ range h, (-a)^(i+1)
  have interval (h : ℕ) : -a ≤ S h ∧ S h < 0 := by
    induction h with
    | zero => simp [S, ha]
    | succ h ih =>
      have hs : S (h+1) = -a * (S h + 1) := by
        unfold S
        rw [sum_range_succ', mul_add, mul_add, mul_sum]
        simp only [pow_succ' (-a) (_+1)]
        ring
      rw [hs]
      constructor
      · nlinarith [mul_neg_of_pos_of_neg ha ih.2]
      · exact mul_neg_of_neg_of_pos (by linarith) (by linarith [ih.1, ha'])
  simp only [Int.cast_one, one_mul]
  exact ⟨(interval n).2.ne, abs_le.mpr ⟨(interval n).1, ((interval n).2.trans ha).le⟩⟩

/-- A monic integral polynomial with all intermediate coefficients equal
to the same binary digit cannot vanish in (-1,0). -/
theorem norm_obstruction {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {M : ℤ[X]} (hm : M.Monic) (ht : aeval (-a) M = 0) (hd : 0 < M.natDegree)
    {e : ℤ} (he : e = 0 ∨ e = 1)
    (flat : ∀ i, 1 ≤ i → i < M.natDegree → M.coeff (M.natDegree-i) = e) : False := by
  let n := M.natDegree - 1
  have hn : M.natDegree = n+1 := by unfold n; omega
  have htop : M.coeff (n+1) = 1 := hn ▸ hm.coeff_natDegree
  rw [aeval_eq_sum_range, hn, sum_range_succ, sum_range_succ', htop, one_smul,
    pow_zero, zsmul_eq_mul, mul_one] at ht
  have hsum : ∑ i ∈ range n, M.coeff (i+1) • (-a)^(i+1) =
      (e : ℝ) * ∑ i ∈ range n, (-a)^(i+1) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hc := flat (M.natDegree-(i+1)) (by omega) (by omega)
    rw [Nat.sub_sub_self (by omega)] at hc
    rw [hc, zsmul_eq_mul]
  rw [hsum] at ht
  have eq : (-a)^(n+1) + (e : ℝ) * ∑ i ∈ range n, (-a)^(i+1) = -(M.coeff 0 : ℝ) := by
    linarith
  have h := short_sum ha ha' he n
  dsimp only at h
  rw [eq, neg_ne_zero, abs_neg, ← Int.cast_abs] at h
  have h₀ : M.coeff 0 ≠ 0 := by exact_mod_cast h.1
  have h₁ : |M.coeff 0| < 1 := by exact_mod_cast h.2.trans_lt ha'
  exact (not_lt_of_ge (Int.one_le_abs h₀)) h₁

end Trinomial
