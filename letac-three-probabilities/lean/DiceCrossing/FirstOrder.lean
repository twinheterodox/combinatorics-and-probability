module

public import DiceCrossing.CubicProbe

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls
variable {A B : Die}

namespace Deal
variable (d : Deal A B)

theorem before_mid (h : d.t.p < 2*d.t.f) : d.t.p = d.s.p ∧ affine d.t.a (d.t.u + d.s.u) := by
  obtain ⟨r,s,c,hc,hc',e⟩ := d.baseRow
  have tm := d.times
  unfold cell at e
  rw [(d.t.mid.mul d.s.mid).zero (by omega),Rat.cast_zero,zero_mul,add_zero] at e
  rcases d.order.lt_or_eq with hp|hp
  · rw [hc hp,Rat.cast_zero] at e
    exact (d.t.independent d.ga ⟨-r,-s,by push_cast; linarith⟩).elim
  rw [hc' hp,Rat.cast_one] at e
  exact ⟨hp,-r,-s,by push_cast; linarith⟩

theorem upperProj (g : Probe) (hg : g 1 = 0) (ha : g d.t.a = 0)
    (hp : g (d.t.a*d.s.a) = 0) :
    cell A B d.t.u 1 (d.t.p+d.t.f) * g d.t.u +
    cell A B 1 d.s.u (d.t.p+d.t.f) * g d.s.u + g (d.t.u*d.s.a) +
    cell A B d.t.a d.s.u (d.t.p+d.t.f) * g (d.t.a*d.s.u) = 0 := by
  have e := d.projected g hg ha (d.t.p+d.t.f)
  have tm := d.times
  unfold cell at *
  rw [(d.t.bot.mul d.s.mid).one (by omega),(d.t.bot.mul d.s.bot).zero (by omega)] at e
  simpa only [hp,zero_mul,one_mul,mul_zero,add_zero] using e

theorem first_order (c : CubicProbe d.t.a d.s.a) : d.t.p = 2*d.t.f := by
  have tm := d.times
  have sb := d.projSquare (shift d.t.a c.g) (by simp [c.first]) (by simp [c.sq d.sum])
  simp only [shift_apply] at sb
  rcases lt_trichotomy d.t.p (2*d.t.f) with h|h|h
  · obtain ⟨he,r,s,e⟩ := d.before_mid h
    have g0 : c.g d.t.u + c.g d.s.u = 0 := by
      rw [←map_add,e,←mul_one (r:ℝ)]
      simp only [←Rat.smul_def,map_add,map_smul,smul_eq_mul,c.one,c.first,mul_zero,zero_add]
    have ga : c.g (d.t.a*d.t.u) + c.g (d.t.a*d.s.u) = 0 := by
      rw [←map_add,←mul_add,e,mul_add,mul_comm d.t.a (r:ℝ),mul_left_comm d.t.a (s:ℝ)]
      simp only [←Rat.smul_def,map_add,map_smul,smul_eq_mul,c.first,c.sq d.sum,mul_zero,zero_add]
    have g1 := d.projSquare c.g c.one c.first
    rw [c.prod] at g1
    have hneq : cell A B d.t.u 1 (2*d.t.f) ≠ cell A B 1 d.s.u (2*d.t.f) := by
      intro ez
      rw [ez,←mul_add,ga,mul_zero,zero_add] at sb
      exact c.third sb
    have gu := (mul_eq_zero.mp (show
        (cell A B d.t.u 1 (2*d.t.f)-cell A B 1 d.s.u (2*d.t.f))*c.g d.t.u = 0 by
      linear_combination g1 - cell A B 1 d.s.u (2*d.t.f)*g0)).resolve_left (sub_ne_zero.mpr hneq)
    have gv : c.g d.s.u = 0 := by linarith
    have up := d.upperProj c.g c.one c.first c.prod
    have hl : cell A B d.t.a d.s.u (d.t.p+d.t.f) = 1 := (d.t.mid.mul d.s.bot).one (by omega)
    rw [hl,c.right d.sum,gu,gv] at up
    have hu : c.g (d.t.a*d.t.u) = 0 := by linarith
    have hv : c.g (d.t.a*d.s.u) = 0 := by linarith
    exact (c.third (by rw [hu,hv] at sb; simpa using sb)).elim
  · exact h
  unfold cell at sb
  rw [(d.t.bot.mul d.s.top).zero (by omega),(d.t.top.mul d.s.bot).zero (by omega)] at sb
  exact (c.third (by simpa using sb)).elim

end Deal
end DiceCrossing
