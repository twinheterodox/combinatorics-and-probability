/- Adapted from Alessandro Baravelli, The Unfair 0–1 Polynomial Conjecture for Trinomial Factors.
   Apache-2.0. Imports relocated and code ported to Lean 4.36.0 by twinheterodox.
   https://github.com/esonde/unfair-polynomials-conjecture/blob/eb51634eb8a76db0957e257427493915fb85d206/lean/v3/Trinomial/Comparison.lean -/
module

public import LightLabel.Trinomial.Expansion

@[expose] public section

/-! # The four entries of the two consecutive columns (§3) -/

noncomputable section
namespace Trinomial.Series

open PowerSeries

/-- The first nonzero coefficient λ_k of 1 - eX - F and the expansion of D. -/
structure First where
  r : ℕ
  s : ℕ
  d : ℕ
  hr : 0 < r
  hs : r < s
  k : ℕ
  hk : 1 ≤ k
  hd : k < d
  P : Polynomial ℤ
  J : Polynomial ℤ
  hp : IsBinary P
  hj : IsBinary J
  rows : Rows (coeffZ P) r s d
  e : ℤ
  digit : e = 0 ∨ e = 1
  trace : coeffZ J r = 1-e
  lam : ℕ → ℝ
  hn : lam k ≠ 0
  identity : ∀ n : ℤ, (difference (coeffZ P) (coeffZ J) r s e n : ℤ) =
    (entry J (r+s) (hr.trans hs) e k lam (n-k*s) - entry P (r+s) hr e k lam (n-k*r) : ℝ)

namespace First

variable (p : First)

abbrev c := coeffZ p.P
abbrev j := coeffZ p.J
abbrev D := difference p.c p.j p.r p.s p.e
abbrev u : ℤ := p.k*p.r
abbrev v : ℤ := p.u+p.s-p.k*p.s
abbrev w : ℤ := p.u+p.r-p.k*p.s
abbrev a := p.lam p.k
abbrev b := p.lam (p.k+1)

theorem hr' : 0 < (p.r : ℤ) := by exact_mod_cast p.hr
theorem hs' : (p.r : ℤ) < p.s := by exact_mod_cast p.hs
theorem hm : 0 < p.r+p.s := by have := p.hr; omega
theorem hks : p.u < p.k*p.s :=
  mul_lt_mul_of_pos_left p.hs' (by have := p.hk; omega)
theorem c0 : p.c 0 = 1 := by simpa using p.rows.top 0 (Nat.zero_le _)
theorem cr : p.c p.r = 1 := by
  simpa using p.rows.top 1 (by have := p.hk; have := p.hd; omega)
theorem cm : p.c (↑(p.r+p.s : ℕ)) = 1 := by
  simpa using p.rows.bottom 0 (by have := p.hk; have := p.hd; omega)

theorem before (n : ℤ) (hn : n < p.u) : p.D n = 0 := by
  have h := p.identity n
  have := p.hks
  unfold u at hn this
  rw [entry_neg (by omega), entry_neg (by omega), sub_self, Int.cast_eq_zero] at h
  exact h

theorem upper_left : (p.D p.u : ℝ) = -p.a := by
  have hr := p.hr'
  have := p.hks
  have h := p.identity p.u
  rw [entry_neg (by omega), show p.u-p.k*p.r = 0 from sub_self _,
    entry_low p.hm _ _ _ _ _ (by omega) hr,
    show coeffZ p.P 0 = 1 from p.c0, Int.cast_one, mul_one, zero_sub] at h
  exact h

/-- The linear coefficient is fixed by the digit at r. Thus k cannot be one. -/
theorem nonlinear : 2 ≤ p.k := by
  have hk := p.hk
  by_contra hn
  have hk' : p.k = 1 := by omega
  have h := p.upper_left
  rw [show p.u = p.r by simp [u,hk']] at h
  have hr := p.hr'
  have hs := p.hs'
  have hz : p.D p.r = 0 := by
    unfold D difference adjust
    rw [show p.j p.r = 1-p.e from p.trace, p.cr, sub_self, p.c0,
      show p.j (p.r-((p.r : ℤ)+p.s)) = 0 from coeffZ_of_neg _ (by omega),
      show p.c (p.r-((p.r : ℤ)+p.s)) = 0 from coeffZ_of_neg _ (by omega),
      show p.j ((p.r : ℤ)-p.s) = 0 from coeffZ_of_neg _ (by omega)]
    ring
  rw [hz, Int.cast_zero, eq_neg_iff_add_eq_zero, zero_add] at h
  exact p.hn h

theorem early (h : ℕ) (hl : 2 ≤ h) (hu : h < p.k) : p.D (h*p.r+p.s) = 0 := by
  have hs := p.hs'
  have hr := p.hr'
  have hlt : (h : ℤ)*p.r + p.s < p.k*p.s := by
    have := mul_le_mul_of_nonneg_right (show (h : ℤ)+1 ≤ p.k by omega)
      (show (0 : ℤ) ≤ p.s by omega)
    rw [add_mul, one_mul] at this
    have := mul_lt_mul_of_pos_left hs (show (0 : ℤ) < h by omega)
    omega
  have he := p.identity (h*p.r+p.s)
  rw [entry_neg (by omega), show (h : ℤ)*p.r+p.s-p.k*p.r =
      p.s-(↑(p.k-h : ℕ) : ℤ)*p.r by rw [Nat.cast_sub hu.le]; ring,
    gap p.hr p.rows p.hp, sub_self, Int.cast_eq_zero] at he
  exact he

theorem lower_left : (p.D (p.u+p.s) : ℝ) = p.a * p.j p.v := by
  have hr := p.hr'
  have hs := p.hs'
  have hks := p.hks
  have he := p.identity (p.u+p.s)
  have hg := gap p.hr p.rows p.hp p.e p.k 0 p.lam
  simp only [Nat.cast_zero, zero_mul, sub_zero] at hg
  rw [show p.u+p.s-p.k*p.r = (p.s : ℤ) from add_sub_cancel_left _ _, hg, sub_zero,
    entry_low p.hm _ _ _ _ _ (by omega) (by omega)] at he
  exact he

theorem upper_right :
    (p.D (p.u+p.r) : ℝ) = p.a * ((p.j p.w : ℝ)-1) - p.b := by
  have hr := p.hr'
  have hs := p.hs'
  have hks := p.hks
  have he := p.identity (p.u+p.r)
  rw [show p.u+p.r-p.k*p.r = (p.r : ℤ) from add_sub_cancel_left _ _,
    entry_low p.hm _ _ _ _ _ (by omega) (by omega), peel, sub_self, low _ p.hm _ _ (by omega),
    entry_low p.hm _ _ _ _ _ (by omega) hr,
    show coeffZ p.P p.r = 1 from p.cr, show coeffZ p.P 0 = 1 from p.c0, Int.cast_one] at he
  change (p.D _ : ℝ) = p.a * (p.j p.w : ℝ) - (p.a*1+p.b*1) at he
  rw [he]
  ring

theorem lower_right :
    (p.D (p.u+((p.r : ℤ)+p.s)) : ℝ) =
      p.a * ((p.k : ℝ)-1-p.e+p.j (p.w+p.s)) + p.b * p.j p.w := by
  have hr := p.hr'
  have hs := p.hs'
  have hks := p.hks
  have hw : p.w < p.r := by unfold w; omega
  have he := p.identity (p.u+((p.r : ℤ)+p.s))
  have hg := gap p.hr p.rows p.hp p.e (p.k+1) 0 p.lam
  simp only [Nat.cast_zero, zero_mul, sub_zero] at hg
  rw [show p.u+((p.r : ℤ)+p.s)-p.k*p.s = p.w+p.s by unfold w; ring,
    show p.u+((p.r : ℤ)+p.s)-p.k*p.r = (↑(p.r+p.s : ℕ) : ℤ) by unfold u; push_cast; ring,
    peel, add_sub_cancel_right, low _ p.hm _ _ (by omega),
    entry_low p.hm _ _ _ _ _ (by omega) (by omega),
    peel, at_m p.hm _ _ p.c0 p.cm,
    show (↑(p.r+p.s : ℕ) : ℤ)-p.r = p.s by push_cast; ring, hg] at he
  change (p.D _ : ℝ) = p.a * (p.j _ : ℝ) + p.b * (p.j _ : ℝ) - (p.a * _ + 0) at he
  rw [he]
  ring

end First
end Trinomial.Series
