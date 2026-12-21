/- Adapted from Alessandro Baravelli, The Unfair 0–1 Polynomial Conjecture for Trinomial Factors.
   Apache-2.0. Imports relocated and code ported to Lean 4.36.0 by twinheterodox.
   https://github.com/esonde/unfair-polynomials-conjecture/blob/eb51634eb8a76db0957e257427493915fb85d206/lean/v3/Trinomial/Rigidity.lean -/
module

public import LightLabel.Trinomial.Comparison

@[expose] public section

/-! # Rigidity for a real formal power series (§3, Lemma 2) -/

noncomputable section
namespace Trinomial.Series

open PowerSeries

/-- The first multiplier is an integer because the first entry is its
negative. The next multiplier cancels before passing back to integers. -/
theorem First.impossible (p : First) : False := by
  let a := -p.D p.u
  have ha : (a : ℝ) = p.a := by rw [show a = -p.D p.u by rfl, Int.cast_neg, p.upper_left, neg_neg]
  have hne : a ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at ha
    exact p.hn ha.symm
  have ll : p.D (p.u+p.s) = a * p.j p.v := by
    apply Int.cast_injective (α := ℝ)
    rw [p.lower_left, Int.cast_mul, ha]
  apply Columns.exclude p.hr' p.hs' p.nonlinear p.hd p.rows (fun n => (p.hp.bounds n).1)
    (fun _ hn => coeffZ_of_neg _ hn) p.hj.coeffZ (fun _ hn => coeffZ_of_neg _ hn)
    p.digit p.trace p.early p.before hne (neg_neg _).symm ll
  change p.D (p.u+((p.r : ℤ)+p.s)) + p.j p.w * p.D (p.u+p.r) =
    a * ((p.k : ℤ)-1-p.e+p.j (p.w+p.s))
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [ha, p.upper_right, p.lower_right]
  have hw : p.j p.w = 0 ∨ p.j p.w = 1 := p.hj.coeffZ _
  rcases hw with hw|hw <;> rw [hw] <;> push_cast <;> ring

/-- Lemma 2. If two binary polynomials have a common product after
substitution of X^r/U and X^s/U in a series F with constant term one,
the two support conditions on P force F ≡ 1 - (1-j_r) X modulo X^d. -/
theorem rigidity {r s d : ℕ} (hr : 0 < r) (hs : r < s) {P J : Polynomial ℤ}
    (hp : IsBinary P) (hj : IsBinary J) (rows : Rows (coeffZ P) r s d)
    {F : ℝ⟦X⟧} (h0 : constantCoeff F = 1)
    (h : series P * subAt (r+s) hr F = series J * subAt (r+s) (hr.trans hs) F) :
    X^d ∣ linear (1-coeffZ J r) - F := by
  classical
  let e := 1-coeffZ J r
  have he : e = 0 ∨ e = 1 := by unfold e; rcases hj.coeffZ r with h|h <;> omega
  let B := linear e - F
  have hc : coeff 0 B = 0 := by simp [B, linear, coeff_zero_eq_constantCoeff_apply, h0]
  change X^d ∣ B
  rw [X_pow_dvd_iff]
  intro i hi
  by_contra hn
  have hex : ∃ k : ℕ, coeff k B ≠ 0 := ⟨i,hn⟩
  let k := Nat.find hex
  have hne : coeff k B ≠ 0 := Nat.find_spec hex
  have hle : k ≤ i := Nat.find_min' hex hn
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun h => hne (h.symm ▸ hc))
  let lam (i : ℕ) := coeff i B
  have hexp : B = X^k * fromIndex lam k := by
    ext n
    rw [coeff_X_pow_mul']
    split
    · rename_i hkn
      rw [fromIndex, coeff_mk, Nat.add_sub_of_le hkn]
    · exact not_ne_iff.mp (Nat.find_min hex (by omega))
  exact First.impossible ⟨r,s,d,hr,hs,k,hk,hle.trans_lt hi,P,J,hp,hj,rows,e,he,
    by unfold e; ring,lam,hne,difference_eq hr (hr.trans hs) he h hexp⟩

end Trinomial.Series
