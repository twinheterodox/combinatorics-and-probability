module

public import DiceCrossing.Window

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Polynomial

/-- Three shifted binary indicator polynomials, with their starts aligned. -/
structure Indicators where
  f : ℕ
  pos : 0 < f
  F : ℤ → ℤ
  G : ℤ → ℤ
  H : ℤ → ℤ
  bits : ∀ i, 0 ≤ F i ∧ F i ≤ 1 ∧ 0 ≤ G i ∧ G i ≤ 1 ∧ 0 ≤ H i ∧ H i ≤ 1
  disj : ∀ i, F i + G (i-f) + H (i-2*f) ≤ 1
  start : F 0 = 1 ∧ G 0 = 1 ∧ H 0 = 1
  neg : ∀ i, i < 0 → F i = 0 ∧ G i = 0 ∧ H i = 0
  P : ℚ[X]
  Q : ℚ[X]
  R : ℚ[X]
  readF : ∀ i, zc P i = F i
  readG : ∀ i, zc Q i = G i
  readH : ∀ i, zc R i = H i
  c : ℚ
  d : ℚ
  eq : Q^2 = R*(P + C c * (X^f*Q) + C d * (X^(2*f)*R))

namespace Indicators
variable (s : Indicators)

def err (l k i : ℤ) :=
  s.G i - s.H i + l*s.H (i-s.f) - k*s.H (i-2*s.f)

def cost (l k i : ℤ) : ℚ :=
  s.F i - 2*(s.G i:ℚ) + (2*l+s.c)*s.G (i-s.f) - 2*k*s.G (i-2*s.f)
  + s.H i - 2*l*s.H (i-s.f) + ((l:ℚ)^2+2*k+s.d)*s.H (i-2*s.f)
  - 2*l*k*s.H (i-3*s.f) + (k:ℚ)^2*s.H (i-4*s.f)

theorem window (l k : ℤ) (n : ℕ) (h : ∀ i : ℤ, i < n → s.err l k i = 0) :
    (∀ i : ℤ, i < 2*(n:ℤ) → s.cost l k i = 0) ∧
    s.cost l k (2*n) = (s.err l k n : ℚ)^2 := by
  let E := s.Q - s.R + C (l:ℚ)*(X^s.f*s.R) - C (k:ℚ)*(X^(2*s.f)*s.R)
  let D := s.P - C 2*s.Q + C (2*l+s.c)*(X^s.f*s.Q) - C (2*(k:ℚ))*(X^(2*s.f)*s.Q)
    + s.R - C (2*(l:ℚ))*(X^s.f*s.R) + C ((l:ℚ)^2+2*k+s.d)*(X^(2*s.f)*s.R)
    - C (2*(l:ℚ)*k)*(X^(3*s.f)*s.R) + C ((k:ℚ)^2)*(X^(4*s.f)*s.R)
  have he (i : ℤ) : zc E i = s.err l k i := by
    simp only [E,err,zc_minus,zc_plus,zc_scale,zc_move,s.readG,s.readH]
    push_cast
    rfl
  have hd (i : ℤ) : zc D i = s.cost l k i := by
    simp only [D,cost,zc_minus,zc_plus,zc_scale,zc_move,s.readF,s.readG,s.readH]
    push_cast
    rfl
  have hr : s.R.coeff 0 = 1 := by rw [←zc_zero,s.readH,s.start.2.2]; norm_num
  have eq : s.R*D=E^2 := by
    unfold D E
    have W := s.eq
    simp only [pow_mul',map_pow,map_add,map_mul,map_ofNat] at W ⊢
    linear_combination -W
  have hw := square_window eq hr (n:=n) (fun i hi => by
    rw [← zc_nat,he,h _ (by omega)]; norm_num)
  simp only [hd,he] at hw
  exact hw
end Indicators
end DiceCrossing
