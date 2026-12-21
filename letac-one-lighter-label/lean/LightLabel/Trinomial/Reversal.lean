/- Adapted from Alessandro Baravelli, The Unfair 0–1 Polynomial Conjecture for Trinomial Factors.
   Apache-2.0. Imports relocated and code ported to Lean 4.36.0 by twinheterodox.
   https://github.com/esonde/unfair-polynomials-conjecture/blob/eb51634eb8a76db0957e257427493915fb85d206/lean/v3/Trinomial/Reversal.lean -/
module

public import LightLabel.Trinomial.Recurrence

@[expose] public section

/-! # Reversing an integral factor (§1)

Reflection about a prescribed degree also works with leading zeroes.
This lets us use the same indexing for every term in the norm.
-/

noncomputable section
namespace Trinomial

open Polynomial Finset

private theorem middle (P : ℤ[X]) (n : ℕ) :
    (P * reflect n P).coeff n = ∑ i ∈ range (n+1), P.coeff i * P.coeff i := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i * (reflect n P).coeff j) n]
  refine sum_congr rfl fun i hi => ?_
  rw [coeff_reflect, revAt_le (Nat.sub_le ..), Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]

private theorem at_one {P : ℤ[X]} {n : ℕ} (h : P.natDegree ≤ n) :
    P.eval 1 = ∑ i ∈ range (n+1), P.coeff i := by
  simp [eval_eq_sum_range' (Nat.lt_succ_of_le h)]

/-- Filaseta's observation. Reversing either integer factor preserves binarity. -/
theorem binary_reflect_factor {N H : ℤ[X]} {d : ℕ} (hd : N.natDegree ≤ d)
    (hc : IsBinary (N * H)) : IsBinary (reflect d N * H) := by
  let J := reflect d N * H
  let n := d + H.natDegree
  have hr : (reflect d N).natDegree ≤ d :=
    natDegree_reflect_le.trans (max_le le_rfl hd)
  have hc' : (N * H).natDegree ≤ n := natDegree_mul_le.trans (Nat.add_le_add_right hd _)
  have hj : J.natDegree ≤ n := natDegree_mul_le.trans (Nat.add_le_add_right hr _)
  have hprod : J * reflect n J = N * H * reflect n (N * H) := by
    unfold J n
    rw [reflect_mul _ _ hr le_rfl, reflect_reflect, reflect_mul _ _ hd le_rfl]
    ring
  have hsum : (reflect d N).eval 1 = N.eval 1 := by
    rw [at_one hr, at_one hd, ← sum_range_reflect N.coeff (d+1)]
    refine sum_congr rfl fun i hi => ?_
    rw [coeff_reflect, revAt_le (Nat.le_of_lt_succ (mem_range.mp hi)), Nat.add_sub_cancel]
  have htotal : ∑ i ∈ range (n+1), (J.coeff i * J.coeff i - J.coeff i) = 0 := by
    rw [sum_sub_distrib, ← middle, hprod, middle, ← at_one hj]
    have he : J.eval 1 = (N*H).eval 1 := by simp only [J, eval_mul, hsum]
    rw [he, at_one hc', sub_eq_zero]
    refine sum_congr rfl fun i _ => ?_
    rcases hc i with h | h <;> simp [h]
  intro i
  by_cases hi : i ≤ n
  · have hpos (j : ℕ) (_ : j ∈ range (n+1)) :
        0 ≤ J.coeff j * J.coeff j - J.coeff j := by
      rcases le_or_gt (J.coeff j) 0 with h | h
      · exact sub_nonneg.mpr (h.trans (mul_self_nonneg _))
      · nlinarith [show 1 ≤ J.coeff j by omega]
    have hi' := (sum_eq_zero_iff_of_nonneg hpos).mp htotal i
      (mem_range.mpr (Nat.lt_succ_of_le hi))
    rw [← mul_sub_one, mul_eq_zero, sub_eq_zero] at hi'
    exact hi'
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (hj.trans_lt (lt_of_not_ge hi)))

/-- The common binomial in the normalized trinomial and its reflection. -/
def U (m : ℕ) : ℤ[X] := 1 + X ^ m

/-- The homogeneous substitution U^d G(X^r / U). -/
def normFactor (m r d : ℕ) (g : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ range (d+1), C (g i) * (X ^ (i*r) * U m ^ (d-i))

theorem U_zero {m : ℕ} (hm : 0 < m) : (U m).eval 0 = 1 := by
  simp [U, zero_pow hm.ne']

theorem normFactor_zero {m r d : ℕ} (hr : 0 < r) (hm : 0 < m) (g : ℕ → ℤ) :
    (normFactor m r d g).eval 0 = g 0 := by
  rw [normFactor, sum_range_succ', eval_add, eval_finsetSum]
  have hz : ∀ i : ℕ, (0 : ℤ) ^ ((i+1)*r) = 0 :=
    fun i => zero_pow (Nat.mul_pos (Nat.succ_pos _) hr).ne'
  simp [eval_mul, eval_pow, hz, U_zero hm]

private theorem U_degree (m n : ℕ) : (U m ^ n).natDegree ≤ n*m :=
  natDegree_pow_le.trans (Nat.mul_le_mul_left n (natDegree_add_le_of_degree_le
    (by simp) (natDegree_X_pow m).le))

private theorem term_degree {r m d i : ℕ} (h : r ≤ m) (hi : i ≤ d) :
    ((X : ℤ[X]) ^ (i*r) * U m ^ (d-i)).natDegree ≤ d*m := by
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  exact (Nat.add_le_add (Nat.mul_le_mul_left i h) (U_degree ..)).trans
    (by rw [← Nat.add_mul, Nat.add_sub_of_le hi])

theorem normFactor_degree {r m d : ℕ} (h : r ≤ m) (g : ℕ → ℤ) :
    (normFactor m r d g).natDegree ≤ d*m := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le ..).trans (term_degree h (Nat.le_of_lt_succ (mem_range.mp hi)))

private theorem reflect_U (m n : ℕ) : reflect (n*m) (U m ^ n) = U m ^ n := by
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    rw [Nat.succ_mul, pow_succ, reflect_mul _ _ (U_degree ..) (by simpa using U_degree m 1), ih]
    simp [U, reflect_add, reflect_one, reflect_monomial, revAt_le le_rfl, add_comm]

/-- Reflection exchanges r and s = m - r in the homogeneous substitution. -/
theorem reflect_normFactor {r s m d : ℕ} (hs : r + s = m) (g : ℕ → ℤ) :
    reflect (d*m) (normFactor m r d g) = normFactor m s d g := by
  have hsum (S : Finset ℕ) (f : ℕ → ℤ[X]) :
      reflect (d*m) (∑ i ∈ S, f i) = ∑ i ∈ S, reflect (d*m) (f i) := by
    induction S using Finset.induction_on with
    | empty => simp [reflect_zero]
    | @insert a S ha ih => rw [sum_insert ha, sum_insert ha, reflect_add, ih]
  unfold normFactor
  rw [hsum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have e : d*m = i*m + (d-i)*m := by rw [← Nat.add_mul, Nat.add_sub_of_le hi']
  have hir : i*r ≤ i*m := Nat.mul_le_mul_left i (by omega)
  rw [reflect_C_mul, e, reflect_mul _ _ (by rwa [natDegree_X_pow]) (U_degree ..),
    reflect_U, reflect_monomial, revAt_le hir, ← hs, Nat.mul_add i r s, Nat.add_sub_cancel_left]

end Trinomial
