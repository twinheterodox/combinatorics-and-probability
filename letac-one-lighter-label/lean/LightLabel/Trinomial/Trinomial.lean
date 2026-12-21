/- Adapted from Alessandro Baravelli, The Unfair 0–1 Polynomial Conjecture for Trinomial Factors.
   Apache-2.0. Imports relocated and code ported to Lean 4.36.0 by twinheterodox.
   https://github.com/esonde/unfair-polynomials-conjecture/blob/eb51634eb8a76db0957e257427493915fb85d206/lean/v3/Trinomial/Trinomial.lean -/
module

public import LightLabel.Trinomial.Reciprocal
public import LightLabel.Trinomial.Norm

@[expose] public section

/-! # The unfair 0–1 polynomial conjecture for trinomial factors -/

noncomputable section
namespace Trinomial

open Polynomial

/-- Turn the normalized product into the two binary polynomials of §2,
then reduce the norm contradiction to the coefficient assertion of §3. -/
theorem FractionalCase.impossible (f : FractionalCase) : False := by
  obtain ⟨P,hP⟩ := (mem_lifts _).mp f.binary.lifts_int
  let M := minpoly ℤ (-f.a)
  let d := M.natDegree
  let g (i : ℕ) := M.coeff (d-i)
  let s := f.m-f.r
  have hr := f.r_pos
  have hm := f.oriented
  have hs : f.r+s = f.m := by unfold s; omega
  have hd : 2 ≤ d := f.degree_ge_two
  have hg : g 0 = 1 := (minpoly.monic f.integral.neg).coeff_natDegree
  obtain ⟨⟨H,hH⟩, hb⟩ := f.norm_and_progression hP
  obtain ⟨hc,rows⟩ := f.rows hs hP hb
  have prod : P = normFactor (f.r+s) f.r d g * H := by rw [hs]; exact hH
  let J := normFactor (f.r+s) s d g * H
  have hj : IsBinary J := by
    rw [prod] at hc
    have h := binary_reflect_factor (normFactor_degree (Nat.le_add_right f.r s) g) hc
    rw [reflect_normFactor (r := f.r) (s := s) rfl] at h
    exact h
  -- The norm obstruction leaves only the intermediate coefficients to determine.
  let e := 1 - coeffZ J f.r
  suffices (e = 0 ∨ e = 1) ∧ ∀ i, 1 ≤ i → i < d → g i = e from
    norm_obstruction f.a_pos f.a_lt_one (minpoly.monic f.integral.neg)
      (minpoly.aeval ..) (show 0 < d by omega) this.1 this.2
  exact Series.intermediate hr (show f.r < s by omega) hg prod
    (show J = _ from rfl) hc hj rows

/-- Theorem 1, for arbitrary exponents and cofactor degree. -/
theorem trinomial_factor {A B : ℝ[X]} (hA : A.Monic) (hB : B.Monic)
    (ha : NonnegativeCoeffs A) (hb : NonnegativeCoeffs B)
    (hs : A.support.card = 3) (hc : IsBinary (A*B)) : IsBinary A ∧ IsBinary B :=
  theorem_of_no_fractional_case FractionalCase.impossible A B hA hB ha hb hs hc

end Trinomial
