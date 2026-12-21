/- Adapted from Alessandro Baravelli, The Unfair 0–1 Polynomial Conjecture for Trinomial Factors.
   Apache-2.0. Imports relocated and code ported to Lean 4.36.0 by twinheterodox.
   https://github.com/esonde/unfair-polynomials-conjecture/blob/eb51634eb8a76db0957e257427493915fb85d206/lean/v3/Trinomial/Support.lean -/
module

public import LightLabel.Trinomial.Normalization
public import LightLabel.Trinomial.Projection
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

@[expose] public section

/-! # The binary product and the support conditions of §3 -/

noncomputable section
namespace Trinomial

open Polynomial

/-- The two support conditions used in the coefficient comparison.
The integer indices include all zeroes on the left. -/
structure Rows (c : ℤ → ℤ) (r s : ℤ) (d : ℕ) : Prop where
  gap : c s = 0
  step : ∀ n, c (n-r) ≤ c n + c (n-(r+s))
  top : ∀ h : ℕ, h ≤ d → c (h*r) = 1
  bottom : ∀ h : ℕ, h < d → c (h*r+(r+s)) = 1

theorem IsBinary.bounds {P : ℤ[X]} (h : IsBinary P) (n : ℤ) :
    0 ≤ Trinomial.coeffZ P n ∧ Trinomial.coeffZ P n ≤ 1 := by
  rcases h.coeffZ n with e | e <;> omega

namespace FractionalCase

variable (f : FractionalCase)

theorem integral : IsIntegral ℤ f.a := by
  simpa only [tri, trinomial_middle_coeff f.r_pos (show f.r < f.m by linarith [f.oriented])]
    using factor_coeff_integral (trinomial_monic (u := (1 : ℝ)) (v := f.a) f.r_pos
      (show f.r < f.m by linarith [f.oriented])) f.monic f.binary f.r

theorem degree_ge_two : 2 ≤ (minpoly ℤ (-f.a)).natDegree := by
  apply (minpoly.two_le_natDegree_iff f.integral.neg).mpr
  rintro ⟨z, hz⟩
  change (z : ℝ) = -f.a at hz
  have h₀ : z < 0 := by exact_mod_cast (show (z : ℝ) < 0 by linarith [f.a_pos])
  have h₁ : -1 < z := by exact_mod_cast (show -1 < (z : ℝ) by linarith [f.a_lt_one])
  omega

/-- Use one divided-difference identity for M and each z^(d-1-h).
The first choice gives the integral cofactor H used in the second. -/
theorem norm_and_progression {P : ℤ[X]}
    (hp : P.map (algebraMap ℤ ℝ) = tri f.r f.m f.a * f.B) :
    let M := minpoly ℤ (-f.a)
    let d := M.natDegree
    normFactor f.m f.r d (fun i => M.coeff (d-i)) ∣ P ∧
      ∀ h < d, f.B.coeff (h*f.r) ≠ 0 := by
  let S := Algebra.adjoin ℤ ({-f.a} : Set ℝ)
  let b : PowerBasis ℤ S := Algebra.adjoin.powerBasis' f.integral.neg
  let ι := S.val.toRingHom
  have hi : Function.Injective ι := fun _ _ h => Subtype.ext h
  have ht : ι b.gen = -f.a := by
    unfold b
    rw [Algebra.adjoin.powerBasis'_gen]
    rfl
  have ha : (tri f.r f.m (-b.gen)).map ι = tri f.r f.m f.a := by
    simp [tri_eq, ht]
  have hm : (tri f.r f.m f.a).Monic := trinomial_monic f.r_pos (by linarith [f.oriented])
  have hP : (P.map (Int.castRingHom S)).map ι = tri f.r f.m f.a * f.B := by
    rw [map_map, ← hp]
    congr 1
  obtain ⟨B, hB⟩ := (mem_lifts _).mp (cofactor_lifts ι hi hm
    ((mem_lifts _).mpr ⟨_, ha⟩) ((mem_lifts _).mpr ⟨_, hP⟩))
  have he : tri f.r f.m (-b.gen) * B = P.map (Int.castRingHom S) := by
    apply Polynomial.map_injective ι hi
    rw [Polynomial.map_mul, ha, hB, hP]
  let M := minpoly ℤ (-f.a)
  have heval : aeval b.gen M = 0 := by
    apply hi
    change S.val (aeval b.gen M) = S.val 0
    rw [← aeval_algHom_apply, map_zero]
    change aeval (ι b.gen) M = 0
    rw [ht]
    exact minpoly.aeval ..
  have hd : 2 ≤ M.natDegree := f.degree_ge_two
  have hm0 : 0 < f.m := by linarith [f.oriented]
  let ℓ := M.natDegree - 1
  have hdeg : M.natDegree = ℓ+1 := by unfold ℓ; omega
  obtain ⟨L,hL,h1⟩ := Projection.last_coordinate b (ℓ := ℓ) hdeg
  obtain ⟨H, hH, hproj⟩ := Projection.norm_quotient L he hL h1 hdeg f.r_pos hm0
    (minpoly.monic f.integral.neg) heval
  have hP0 : P.eval 0 = 1 := by
    have hb : f.B.eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero, f.constant_one]
    have hc := congrArg (fun Q : ℝ[X] => Q.coeff 0) hp
    simp [coeff_zero_eq_eval_zero, tri_eq, hb, zero_pow f.r_pos.ne',
      zero_pow hm0.ne'] at hc
    exact hc
  have h0 : H.eval 0 = 1 := by
    rw [hH, eval_mul, normFactor_zero f.r_pos hm0, Nat.sub_zero, ← hdeg,
      (minpoly.monic f.integral.neg).coeff_natDegree, one_mul] at hP0
    exact hP0
  constructor
  · exact ⟨H, by simpa only [← hdeg] using hH⟩
  · intro h hh
    change h < M.natDegree at hh
    have hentry := Projection.progression_entry L he hL h1 hproj hm0 h0 h (by omega)
    rw [← hB, coeff_map]
    intro hz
    have hb : B.coeff (h*f.r) = 0 := hi (hz.trans (map_zero ι).symm)
    simp [hb] at hentry

private theorem bounds (n : ℤ) : 0 ≤ coeffZ f.B n ∧ coeffZ f.B n ≤ 1 := by
  have h : 0 ≤ coeffZ f.B n := by unfold coeffZ; split; apply f.nonnegative; rfl
  have h' (i : ℤ) : 0 ≤ coeffZ f.B i := by unfold coeffZ; split; apply f.nonnegative; rfl
  refine ⟨h, ?_⟩
  have hu : coeffZ (tri f.r f.m f.a * f.B) n ≤ 1 := by
    rcases f.binary.coeffZ n with e | e <;> simp [e]
  rw [recurrence] at hu
  linarith [h' (n-f.m), mul_nonneg f.a_pos.le (h' (n-f.r))]

private theorem small (n : ℤ) : f.a * coeffZ f.B n < 1 :=
  lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left (f.bounds n).2 f.a_pos.le)
    f.a_lt_one

theorem rows {P : ℤ[X]} {s d : ℕ} (hs : f.r + s = f.m)
    (hp : P.map (algebraMap ℤ ℝ) = tri f.r f.m f.a * f.B)
    (hnz : ∀ h < d, f.B.coeff (h*f.r) ≠ 0) : IsBinary P ∧ Rows (coeffZ P) f.r s d := by
  have hc : IsBinary P := by
    intro n
    have h := f.binary n
    rw [← hp, coeff_map] at h
    change (P.coeff n : ℝ) = 0 ∨ (P.coeff n : ℝ) = 1 at h
    exact_mod_cast h
  have eq (n : ℤ) : ((coeffZ P n : ℤ) : ℝ) =
      coeffZ f.B n + coeffZ f.B (n-(f.r+s)) + f.a * coeffZ f.B (n-f.r) := by
    have h := recurrence f.r f.m f.a f.B n
    rw [← hp, ← hs, Nat.cast_add] at h
    convert! h using 1
    simp only [coeffZ, coeff_map]
    split <;> simp
  have pos (n : ℤ) (h : 0 < ((coeffZ P n : ℤ) : ℝ)) : coeffZ P n = 1 :=
    (hc.coeffZ _).resolve_left (by intro hz; simp [hz] at h)
  have hzero (n : ℤ) (h : coeffZ P n = 0) :
      coeffZ f.B n = 0 ∧ coeffZ f.B (n-f.r) = 0 := by
    have e := eq n
    rw [h, Int.cast_zero] at e
    have h₁ := (f.bounds n).1
    have h₂ := (f.bounds (n-(f.r+s))).1
    have h₃ := (f.bounds (n-f.r)).1
    constructor
    · linarith [mul_nonneg f.a_pos.le h₃]
    · by_contra hn
      linarith [mul_pos f.a_pos (lt_of_le_of_ne h₃ (Ne.symm hn))]
  have hpos (h : ℕ) (hh : h < d) : 0 < coeffZ f.B (h*f.r) := by
    apply lt_of_le_of_ne (f.bounds _).1
    rw [← Nat.cast_mul, coeffZ_natCast]
    exact (hnz h hh).symm
  have hb : coeffZ f.B 0 = 1 := f.constant_one
  have hr := f.r_pos
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · have e := eq (f.r+s)
    rw [sub_self, add_sub_cancel_left, hb] at e
    have hu : ((coeffZ P (f.r+s) : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (hc.bounds (f.r+s)).2
    have hz : coeffZ f.B s = 0 := by
      by_contra hn
      linarith [(f.bounds (f.r+s)).1, mul_pos f.a_pos
        (lt_of_le_of_ne (f.bounds s).1 (Ne.symm hn))]
    have e' := eq s
    rw [hz, coeffZ_of_neg f.B (show (s : ℤ) - (f.r+s) < 0 by omega)] at e'
    apply (hc.coeffZ _).resolve_right
    intro h
    rw [h, Int.cast_one] at e'
    linarith [f.small (s-f.r)]
  · intro n
    by_contra hn
    obtain ⟨h₁,h₂,h₃⟩ : coeffZ P n = 0 ∧ coeffZ P (n-(f.r+s)) = 0 ∧
        coeffZ P (n-f.r) = 1 := by
      have := hc.bounds (n-f.r)
      have := hc.bounds n
      have := hc.bounds (n-(f.r+s))
      omega
    have e := eq (n-f.r)
    rw [h₃, Int.cast_one, (hzero _ h₁).2, show n-f.r-(f.r+s) = n-(f.r+s)-f.r by ring,
      (hzero _ h₂).2] at e
    linarith [f.small (n-f.r-f.r)]
  · rintro (_|h) hh
    · simp only [Nat.cast_zero, zero_mul]
      apply pos
      rw [eq, hb]
      linarith [(f.bounds (0-(f.r+s))).1, mul_nonneg f.a_pos.le (f.bounds (0-f.r)).1]
    · apply pos
      rw [eq, Nat.cast_succ, add_mul, one_mul, add_sub_cancel_right]
      linarith [(f.bounds (h*f.r+f.r)).1, (f.bounds (h*f.r+f.r-(f.r+s))).1,
        mul_pos f.a_pos (hpos h hh)]
  · intro h hh
    apply pos
    rw [eq, add_sub_cancel_right]
    linarith [hpos h hh, (f.bounds (h*f.r+(f.r+s))).1,
      mul_nonneg f.a_pos.le (f.bounds (h*f.r+(f.r+s)-f.r)).1]

end FractionalCase
end Trinomial
