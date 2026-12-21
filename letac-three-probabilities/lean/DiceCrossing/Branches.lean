module

public import DiceCrossing.Edges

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

theorem delayed (hp : d.s.p = 3*d.t.f) :
    coeff i t.H = 2*coeff i t.G ∧ coeff i s.H = 3*coeff i t.G := by
  have p := d.first_order c
  have tm := d.times
  obtain ⟨_,hu,hn,hv⟩ := d.upper_times c (by omega)
  let g := shift d.t.a c.g
  have g1 : g 1 = 0 := by simp [g,c.first]
  have ga : g d.t.a = 0 := c.sq d.sum
  have h₂ := w.second z c g g1 ga
  have hq := d.projSquare g g1 ga
  have l : cell A B d.t.u 1 (2*d.t.f) = 1 := (d.t.bot.mul d.s.top).one (by omega)
  have r : cell A B 1 d.s.u (2*d.t.f) = 0 := (d.t.top.mul d.s.bot).zero (by omega)
  rw [l,r,zero_mul,add_zero,one_mul] at hq
  have hd : d.t.f ∣ 3*d.t.f := by simp
  rw [hp,z.shifted_away _ _ (by omega) (by simp) hd w.sh,mul_zero,add_zero] at h₂
  have ht : coeff i t.H = 2*coeff i t.G := by
    apply mul_left_cancel₀ (show g d.t.u ≠ 0 from hn)
    linear_combination h₂ - (2*coeff i t.G)*hq
  have e := d.relative_coeff t s c.g c.one (3*d.t.f+i)
  rw [c.first,hu,c.prod,hp,show d.t.p+d.t.f=3*d.t.f by omega,shifted_self,shifted_self,
    z.product w.th w.sg t.h s.g,w.first z c,ht,
    z.shifted_away _ _ (by omega) hd (dvd_add dvd_rfl hd) (w.tg.mul w.sh),
    z.shifted_away _ _ (by omega) hd (dvd_add (by simp [p]) hd) (w.th.mul w.sh),
    hv,c.right d.sum,hu] at e
  refine ⟨ht,mul_left_cancel₀ hn ?_⟩
  linear_combination e

theorem together (hp : d.s.p = 2*d.t.f) : coeff i t.H = coeff i s.H := by
  have p := d.first_order c
  have tm := d.times
  have hq := d.projSquare c.g c.one c.first
  have l : cell A B d.t.u 1 (2*d.t.f) = 1 := (d.t.bot.mul d.s.top).one (by omega)
  have r : cell A B 1 d.s.u (2*d.t.f) = 1 := (d.t.top.mul d.s.bot).one (by omega)
  rw [l,r,one_mul,one_mul,c.prod,add_zero] at hq
  by_cases hu : c.g d.t.u = 0
  swap
  · have h₂ := w.second z c c.g c.one c.first
    rw [hp,shifted_self,c.prod] at h₂
    apply mul_left_cancel₀ hu
    linear_combination h₂ - coeff i s.H * hq
  have hv : c.g d.s.u = 0 := by linarith
  have up := d.upperProj c.g c.one c.first c.prod
  have h₀ : cell A B d.t.a d.s.u (d.t.p+d.t.f) = 1 := (d.t.mid.mul d.s.bot).one (by omega)
  rw [h₀,c.right d.sum,hu,hv,mul_zero,mul_zero,one_mul,zero_add,zero_add] at up
  have q := d.projSquare (shift d.t.a c.g) (by simp [c.first]) (by simp [c.sq d.sum])
  rw [l,r,one_mul,one_mul,shift_apply,shift_apply,shift_apply] at q
  have hn : c.g (d.t.a*d.t.u) ≠ 0 := by
    intro ez
    exact c.third (by linarith)
  have e := d.relative_coeff t s c.g c.one (3*d.t.f+i)
  rw [c.first,hu,hv,c.prod,show d.t.p+d.t.f=3*d.t.f by omega,
    show d.t.f+d.s.p=3*d.t.f by omega,shifted_self,shifted_self,
    z.product w.th w.sg t.h s.g,z.product w.tg w.sh t.g s.h,w.first z c,
    z.shifted_away _ _ (by omega) (by simp) (dvd_add (by simp [p]) (by simp [hp])) (w.th.mul w.sh),
    c.right d.sum,hu] at e
  apply mul_left_cancel₀ hn
  linear_combination -e + (coeff i t.G+coeff i s.H)*up

end Block
end DiceCrossing
