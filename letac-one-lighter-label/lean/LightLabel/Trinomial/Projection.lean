/- Adapted from Alessandro Baravelli, The Unfair 0–1 Polynomial Conjecture for Trinomial Factors.
   Apache-2.0. Imports relocated and code ported to Lean 4.36.0 by twinheterodox.
   https://github.com/esonde/unfair-polynomials-conjecture/blob/eb51634eb8a76db0957e257427493915fb85d206/lean/v3/Trinomial/Projection.lean -/
module

public import LightLabel.Trinomial.Reversal
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

@[expose] public section

/-! # The last coordinate of a divided difference (§2)

Let d = ℓ+1 and let L pick out the coefficient of t^ℓ. For deg f ≤ d the
last coordinate of (f(y)-f(t))/(y-t) is just the degree-d coefficient of f.
We use y = U/X^r and clear the denominators. Taking f to be the minimal
polynomial gives the quotient H. Taking f = z^(ℓ-h) gives the entry at hr.
-/

noncomputable section
namespace Trinomial.Projection

open Polynomial Finset

/-- Identify a polynomial with its finitely supported sequence of coefficients. -/
def coeffEquiv (R : Type*) [CommRing R] : R[X] ≃+ (ℕ →₀ R) :=
  AddMonoidAlgebra.coeffAddEquiv

variable {R : Type*} [CommRing R] (L : R →ₗ[ℤ] ℤ)

/-- Apply L coefficientwise. -/
def project : R[X] →+ ℤ[X] :=
  (coeffEquiv ℤ).symm.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom L.toAddMonoidHom).comp (coeffEquiv R).toAddMonoidHom)

theorem coeff_project (B : R[X]) (n : ℕ) : (project L B).coeff n = L (B.coeff n) := rfl

private theorem project_mul (Q : ℤ[X]) (B : R[X]) :
    project L (Q.map (Int.castRingHom R) * B) = Q * project L B := by
  ext n
  rw [coeff_project, coeff_mul, coeff_mul, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_map, Int.coe_castRingHom, ← zsmul_eq_mul, map_smul, smul_eq_mul, coeff_project]

private theorem project_C (v : R) : project L (C v) = C (L v) := by
  ext n
  simp only [coeff_project, coeff_C]
  split <;> simp

/-- X^(dr) f(U/X^r), for deg f ≤ d. -/
def substitute (m r d : ℕ) (f : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ range (d+1), C (f.coeff i) * (X ^ ((d-i)*r) * U m ^ i)

private theorem substitute_eq (m r d : ℕ) (f : ℤ[X]) :
    substitute m r d f = normFactor m r d (fun i => f.coeff (d-i)) := by
  unfold substitute normFactor
  rw [← sum_range_reflect _ (d+1)]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]

variable {t : R} {B : R[X]} {P : ℤ[X]} {r m ℓ : ℕ}
    (hprod : tri r m (-t) * B = P.map (Int.castRingHom R))
    (hL : ∀ i < ℓ, L (t^i) = 0) (h1 : L (t^ℓ) = 1)

include hprod hL h1 in
/-- In the divided difference of z^i, only the term t^ℓ can survive.
It occurs exactly when i = ℓ+1. -/
private theorem power_difference (i : ℕ) (hi : i ≤ ℓ+1) :
    U m ^ i * project L B - X ^ (i*r) * project L (C (t^i) * B) =
      if i = ℓ+1 then X ^ (ℓ*r) * P else 0 := by
  let u := (U m).map (Int.castRingHom R)
  let v := C t * X^r
  have ha : (u - v) * B = P.map (Int.castRingHom R) := by
    rw [← hprod, tri_eq]
    simp only [u, v, U, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_pow, map_X, map_neg]
    ring
  -- Multiply the difference of powers by B before taking the coordinate.
  have hd : (u^i - v^i) * B =
      ∑ j ∈ range i, (X ^ (j*r) * U m ^ (i-1-j) * P).map (Int.castRingHom R) * C (t^j) := by
    rw [← (Commute.all v u).mul_neg_geom_sum₂, mul_comm (u-v), mul_assoc, ha, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [v, u, Polynomial.map_mul, Polynomial.map_pow, map_X, map_pow,
      mul_pow, mul_comm j r, pow_mul]
    ring
  have e := congrArg (project L) hd
  rw [sub_mul, map_sub, show u^i = (U m ^ i).map (Int.castRingHom R) from
    (Polynomial.map_pow _ _).symm, project_mul,
    show v^i * B = (X ^ (i*r)).map (Int.castRingHom R) * (C (t^i) * B) by
      simp only [v, Polynomial.map_pow, map_X, map_pow, mul_pow, mul_comm i r, pow_mul]
      ring, project_mul, map_sum] at e
  rw [e]
  simp_rw [project_mul, project_C]
  have zeroes (n : ℕ) (hn : n ≤ ℓ) :
      ∑ j ∈ range n, X ^ (j*r) * U m ^ (i-1-j) * P * C (L (t^j)) = 0 := by
    exact sum_eq_zero fun j hj => by rw [hL j ((mem_range.mp hj).trans_le hn), C_0, mul_zero]
  split
  · rename_i h
    rw [h, sum_range_succ, ← h, zeroes ℓ le_rfl, h, h1]
    simp
  · exact zeroes i (by omega)

include hprod hL h1 in
/-- The divided-difference identity of §2 after multiplication by X^(ℓr).
For degree below ℓ+1 the right-hand side vanishes. -/
theorem divided_difference {f : ℤ[X]} (hf : f.natDegree ≤ ℓ+1) :
    substitute m r (ℓ+1) f * project L B -
      X ^ ((ℓ+1)*r) * project L (C (aeval t f) * B) =
      C (f.coeff (ℓ+1)) * (X ^ (ℓ*r) * P) := by
  have he : project L (C (aeval t f) * B) =
      ∑ i ∈ range (ℓ+1+1), C (f.coeff i) * project L (C (t^i) * B) := by
    ext n
    rw [coeff_project, coeff_C_mul, aeval_eq_sum_range' (Nat.lt_succ_of_le hf), sum_mul,
      map_sum, finsetSum_coeff]
    simp only [smul_mul_assoc, map_smul, smul_eq_mul, coeff_C_mul, coeff_project]
  rw [substitute, sum_mul, he, mul_sum, ← sum_sub_distrib]
  calc
    _ = ∑ i ∈ range (ℓ+1+1), if i = ℓ+1 then C (f.coeff i) * (X ^ (ℓ*r) * P) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      have hil := Nat.le_of_lt_succ (mem_range.mp hi)
      have hp : (X : ℤ[X]) ^ ((ℓ+1)*r) = X ^ ((ℓ+1-i)*r) * X ^ (i*r) := by
        rw [← pow_add, ← Nat.add_mul, Nat.sub_add_cancel hil]
      rw [hp]
      calc
        _ = C (f.coeff i) * X ^ ((ℓ+1-i)*r) *
            (U m ^ i * project L B - X ^ (i*r) * project L (C (t^i) * B)) := by ring
        _ = _ := by
          rw [power_difference L hprod hL h1 i hil]
          split
          · subst i
            simp
          · rw [mul_zero]
    _ = _ := by rw [sum_ite_eq', ite_eq_left (mem_range.mpr (Nat.lt_succ_self _))]

private theorem coprime_X {N : ℤ[X]} (h : N.eval 0 = 1) : IsCoprime N X := by
  obtain ⟨Q, hQ⟩ := (X_dvd_iff (f := N - 1)).mpr (by simp [coeff_zero_eq_eval_zero, h])
  exact ⟨1, -Q, by rw [one_mul, neg_mul, mul_comm Q, ← hQ]; ring⟩

include hprod hL h1 in
/-- Take f = M. Since N(0) = 1, the quotient H is integral. -/
theorem norm_quotient {M : ℤ[X]} (hd : M.natDegree = ℓ+1)
    (hr : 0 < r) (hm : 0 < m) (hM : M.Monic) (ht : aeval t M = 0) :
    ∃ H : ℤ[X], P = normFactor m r (ℓ+1) (fun i => M.coeff (ℓ+1-i)) * H ∧
      project L B = X ^ (ℓ*r) * H := by
  let N := normFactor m r (ℓ+1) (fun i => M.coeff (ℓ+1-i))
  have htop : M.coeff (ℓ+1) = 1 := hd ▸ hM.coeff_natDegree
  have hN : N.eval 0 = 1 := (normFactor_zero hr hm _).trans htop
  have he : N * project L B = X ^ (ℓ*r) * P := by
    simpa only [substitute_eq, ht, C_0, zero_mul, map_zero, mul_zero, sub_zero, htop,
      C_1, one_mul] using divided_difference L hprod hL h1 hd.le
  have hdvd : N ∣ P := (coprime_X hN).pow_right.dvd_of_dvd_mul_left ⟨_, he.symm⟩
  obtain ⟨H, hH⟩ := hdvd
  refine ⟨H, hH, ?_⟩
  have hn : N ≠ 0 := by intro h; simp [h] at hN
  apply mul_left_cancel₀ hn
  rw [he, hH, mul_left_comm]

include hprod hL h1 in
/-- Take f = z^(ℓ-h). We determine the whole projected polynomial. -/
theorem monomial_projection {H : ℤ[X]} (hH : project L B = X ^ (ℓ*r) * H)
    (h : ℕ) (hh : h ≤ ℓ) :
    project L (C (t^(ℓ-h)) * B) = X ^ (h*r) * (U m ^ (ℓ-h) * H) := by
  have hi : ℓ-h < ℓ+1 := by omega
  have hs : substitute m r (ℓ+1) (X^(ℓ-h)) = X ^ ((h+1)*r) * U m ^ (ℓ-h) := by
    simp [substitute, coeff_X_pow, apply_ite C, ite_mul, hi.le,
      show ℓ+1-(ℓ-h) = h+1 by omega]
  have e := divided_difference L hprod hL h1 (f := X^(ℓ-h)) (by rw [natDegree_X_pow]; omega)
  rw [hs, aeval_X_pow, coeff_X_pow, ite_eq_right hi.ne', C_0, zero_mul, sub_eq_zero, hH] at e
  apply mul_left_cancel₀ (pow_ne_zero ((ℓ+1)*r) (X_ne_zero (R := ℤ)))
  rw [← e, Nat.succ_mul, Nat.succ_mul, pow_add, pow_add]
  ring

include hprod hL h1 in
/-- The coefficient of X^(hr) is one since both U and H have constant term one. -/
theorem progression_entry {H : ℤ[X]} (hH : project L B = X ^ (ℓ*r) * H)
    (hm : 0 < m) (h0 : H.eval 0 = 1) (h : ℕ) (hh : h ≤ ℓ) :
    L (t^(ℓ-h) * B.coeff (h*r)) = 1 := by
  have he := monomial_projection L hprod hL h1 hH h hh
  have hc : (U m ^ (ℓ-h) * H).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_mul, eval_pow, U_zero hm, one_pow, h0, one_mul]
  rw [← coeff_C_mul, ← coeff_project, he]
  simpa only [zero_add, hc] using coeff_X_pow_mul (U m ^ (ℓ-h) * H) (h*r) 0

/-- Fix the last coordinate once for both choices of f. -/
theorem last_coordinate (b : PowerBasis ℤ R) {ℓ : ℕ} (hd : b.dim = ℓ+1) :
    ∃ L : R →ₗ[ℤ] ℤ, (∀ i < ℓ, L (b.gen^i) = 0) ∧ L (b.gen^ℓ) = 1 := by
  let j : Fin b.dim := ⟨ℓ, by omega⟩
  refine ⟨b.basis.coord j, ?_, ?_⟩
  · intro i hi
    let l : Fin b.dim := ⟨i, by omega⟩
    have hne : l ≠ j := ne_of_lt (show l < j from hi)
    rw [Module.Basis.coord_apply, ← b.basis_eq_pow l, b.basis.repr_self_apply]
    simp [hne]
  · rw [Module.Basis.coord_apply, ← b.basis_eq_pow j, b.basis.repr_self_apply]
    simp

end Trinomial.Projection
