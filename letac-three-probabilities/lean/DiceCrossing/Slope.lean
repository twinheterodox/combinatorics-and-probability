module

public import DiceCrossing.Branches

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls PowerSeries
variable {A B : Die} {d : Deal A B} {t : Scale d.t} {s : Scale d.s} {n i : ℕ}
namespace Block
variable (w : Block t s n) (z : Edge d.t.f n i) (c : CubicProbe d.t.a d.s.a)
include w z c

theorem joint (hp : d.s.p = 2*d.t.f) : coeff i t.H = 2*coeff i t.G := by
  have p := d.first_order c
  have tm := d.times
  let g := shift d.t.a c.g
  have g1 : g 1 = 0 := by simp [g,c.first]
  have ga : g d.t.a = 0 := c.sq d.sum
  have h₂ := w.second z c g g1 ga
  have hq := d.projSquare g g1 ga
  have l : cell A B d.t.u 1 (2*d.t.f) = 1 := (d.t.bot.mul d.s.top).one (by omega)
  have r : cell A B 1 d.s.u (2*d.t.f) = 1 := (d.t.top.mul d.s.bot).one (by omega)
  rw [l,r,one_mul,one_mul] at hq
  rw [hp,shifted_self,← w.together z c hp] at h₂
  apply mul_left_cancel₀ (show g (d.t.a*d.s.a) ≠ 0 from c.third)
  linear_combination -h₂ + coeff i t.H * hq

theorem slopes : coeff i s.G = coeff i t.G ∧ coeff i t.H = 2*coeff i t.G ∧
    (coeff i s.H = 2*coeff i s.G ∨ coeff i s.H = 3*coeff i s.G) := by
  have e := w.first z c
  refine ⟨e,?_⟩
  rcases (d.orders c).2 with hp|hp
  · rw [e,←w.together z c hp]
    exact ⟨w.joint z c hp,.inl (w.joint z c hp)⟩
  rw [e]
  exact ⟨(w.delayed z c hp).1,.inr (w.delayed z c hp).2⟩

end Block
end DiceCrossing
