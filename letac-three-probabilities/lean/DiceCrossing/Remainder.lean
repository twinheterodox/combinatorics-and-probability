module

public import DiceCrossing.Separate

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls PowerSeries
variable {A : Die} {t : Hand A} {n : ℕ} {P : Series}

namespace Scale
variable (s : Scale t)

theorem on_grid (s : Scale t) (h : regular t.f n P)
    (p : t.p = 2*t.f) (hn : n < 3*t.f) (hp : ∀ i, digit (coeff i (P*ink A 1)))
    (i : ℕ) (hi : i < n) (hd : t.f ∣ i) : digit (coeff i P) := by
  rw [←isolate h hi.le (ink_one t)]
  · exact hp _
  intro j hj he
  have hm := short_divisors t.pos (by omega) (Nat.dvd_sub hd he)
  rcases hm with u|u|u
  · omega
  · rw [u]; exact s.occupied.1
  rw [u,←p]; exact s.occupied.2

theorem remainder (g : regular t.f n s.G) (h : regular t.f n s.H)
    (p : t.p=2*t.f) (hn : n < 3*t.f)
    (hr : regular t.f n P) (hp : ∀ i, digit (coeff i (P*ink A 1))) :
    digit (coeff n (P*ink A 1) - coeff n P) := by
  let D := ink A 1
  let V := (antidiagonal n).erase (n,0)
  have hv : coeff n (P*D) - coeff n P =
      ∑ x ∈ V, coeff x.1 P * coeff x.2 D := by
    rw [coeff_mul,← add_sum_erase _ _ (show (n,0) ∈ antidiagonal n by simp)]
    have hd : coeff 0 D = 1 := by rw [coeff_zero_eq_constantCoeff_apply]; exact ink_one t
    simp only [V,hd,mul_one,add_sub_cancel_left]
  rw [hv]
  have prop (x : ℕ × ℕ) (hx : x ∈ V) (hz : coeff x.1 P * coeff x.2 D ≠ 0) :
      x.1+x.2=n ∧ x.1 < n ∧ t.f ∣ x.1 ∧ coeff x.2 D = 1 := by
    obtain ⟨hne,hx'⟩ := mem_erase.mp hx
    have he : x.1+x.2=n := mem_antidiagonal.mp hx'
    have hl : x.1 < n := by
      by_contra! hq
      exact hne (Prod.ext (by change x.1=n;omega) (by change x.2=0;omega))
    refine ⟨he,hl,?_,(ink_digit ..).resolve_left fun e => hz (by rw [show coeff x.2 D = 0 from e,mul_zero])⟩
    by_contra hd
    exact hz (by rw [hr _ hl hd,zero_mul])
  by_cases hx : ∃ x ∈ V, coeff x.1 P * coeff x.2 D ≠ 0
  swap
  · push Not at hx
    exact .inl (sum_eq_zero hx)
  obtain ⟨x,hx,hz⟩ := hx
  obtain ⟨ex,lx,dx,cx⟩ := prop x hx hz
  rw [sum_eq_single_of_mem x hx,cx,mul_one]
  · exact s.on_grid hr p hn hp _ lx dx
  intro y hy hne
  by_contra hz'
  obtain ⟨ey,_,dy,cy⟩ := prop y hy hz'
  rcases lt_trichotomy x.2 y.2 with hl|hl|hl
  · have e := s.separate g h p hn hl (by omega)
      (by rw [show y.2-x.2=x.1-y.1 by omega]; exact Nat.dvd_sub dx dy) cx
    exact one_ne_zero (cy.symm.trans e)
  · exact hne (Prod.ext (by omega) hl.symm)
  have e := s.separate g h p hn hl (by omega)
    (by rw [show x.2-y.2=y.1-x.1 by omega]; exact Nat.dvd_sub dy dx) cy
  exact one_ne_zero (cx.symm.trans e)

end Scale
end DiceCrossing
