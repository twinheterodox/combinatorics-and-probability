module

public import DiceCrossing.FirstOrder

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls
variable {A B : Die}
namespace Deal
variable (d : Deal A B)

theorem upper_times (c : CubicProbe d.t.a d.s.a) (h : d.t.p < d.s.p) :
    d.s.p = 3*d.t.f ∧ c.g d.t.u = 0 ∧ c.g (d.t.a*d.t.u) ≠ 0 ∧
    c.g d.s.u = c.g (d.t.a*d.t.u) := by
  have tm := d.times
  have e := d.first_order c
  have p1 : cell A B d.t.u 1 (2*d.t.f) = 1 := (d.t.bot.mul d.s.top).one (by omega)
  have p2 : cell A B 1 d.s.u (2*d.t.f) = 0 := (d.t.top.mul d.s.bot).zero (by omega)
  have h1 := d.projSquare c.g c.one c.first
  have h2 := d.projSquare (shift d.t.a c.g) (by simp [c.first]) (by simp [c.sq d.sum])
  rw [p1,p2,one_mul,zero_mul,add_zero,c.prod,add_zero] at h1
  rw [p1,p2,one_mul,zero_mul,add_zero,shift_apply,shift_apply] at h2
  have hn : c.g (d.t.a*d.t.u) ≠ 0 := fun z => c.third (by rwa [z,zero_add] at h2)
  have h3 := d.upperProj c.g c.one c.first c.prod
  have hp : cell A B d.t.a d.s.u (d.t.p+d.t.f) = 0 := (d.t.mid.mul d.s.bot).zero (by omega)
  rw [hp,zero_mul,add_zero,c.right d.sum,h1,mul_zero,zero_add] at h3
  have gv : c.g d.s.u ≠ 0 := by
    intro z
    rw [z,mul_zero,zero_add,sub_eq_zero] at h3
    exact hn h3.symm
  rcases lt_trichotomy d.s.p (3*d.t.f) with he|he|he
  · have z := d.projected c.g c.one c.first d.s.p
    unfold cell at z
    rw [(d.t.top.mul d.s.bot).one (by omega),(d.t.bot.mul d.s.mid).zero (by omega),
      (d.t.mid.mul d.s.bot).zero (by omega),(d.t.bot.mul d.s.bot).zero (by omega),h1,c.prod] at z
    exact (gv (by simpa using z)).elim
  · have hz : cell A B 1 d.s.u (d.t.p+d.t.f) = 1 := (d.t.top.mul d.s.bot).one (by omega)
    rw [hz,one_mul] at h3
    exact ⟨he,h1,hn,by linarith⟩
  have hz : cell A B 1 d.s.u (d.t.p+d.t.f) = 0 := (d.t.top.mul d.s.bot).zero (by omega)
  rw [hz,zero_mul,zero_add,sub_eq_zero] at h3
  exact (hn h3.symm).elim

theorem orders (c : CubicProbe d.t.a d.s.a) :
    d.t.p = 2*d.t.f ∧ (d.s.p = 2*d.t.f ∨ d.s.p = 3*d.t.f) := by
  have e := d.first_order c
  exact ⟨e,d.order.eq_or_lt.imp (fun h => h.symm.trans e) (fun h => (d.upper_times c h).1)⟩
end Deal
end DiceCrossing
