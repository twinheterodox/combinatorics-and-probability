module

public import DiceCrossing.Regular

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls PowerSeries
variable {A B : Die} {d : Deal A B} {t : Scale d.t} {s : Scale d.s} {n i : ℕ}

structure Block {A B : Die} {d : Deal A B} (t : Scale d.t) (s : Scale d.s)
    (n : ℕ) : Prop where
  tg : regular d.t.f n t.G
  sg : regular d.t.f n s.G
  th : regular d.t.f n t.H
  sh : regular d.t.f n s.H

namespace Block
variable (w : Block t s n) (z : Edge d.t.f n i) (c : CubicProbe d.t.a d.s.a)
include w z c

theorem first : coeff i s.G = coeff i t.G := by
  obtain ⟨g,hg,ha⟩ := detects (d.t.irr d.h)
  have e := d.relative_coeff t s g hg (d.t.f+i)
  obtain ⟨p,q⟩ := d.orders c
  have ds : d.t.f ∣ d.s.p := by rcases q with h|h <;> rw [h] <;> simp
  have tm := d.times
  have l : 2*d.t.f ≤ d.s.p := by omega
  rw [shifted_self,shifted_self,
    z.shifted_away _ _ (by omega) dvd_rfl (by simp [p]) w.th,
    z.shifted_away _ _ (by omega) dvd_rfl ds w.sh,
    z.shifted_away _ _ (by omega) dvd_rfl (by simp) (w.tg.mul w.sg),
    z.shifted_away _ _ (by omega) dvd_rfl (dvd_add (by simp [p]) dvd_rfl) (w.th.mul w.sg),
    z.shifted_away _ _ (by omega) dvd_rfl (dvd_add dvd_rfl ds) (w.tg.mul w.sh),
    z.shifted_away _ _ (by omega) dvd_rfl (dvd_add (by simp [p]) ds) (w.th.mul w.sh)] at e
  simp only [mul_zero,add_zero] at e
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ha)).symm

theorem second (g : Probe) (hg : g 1 = 0) (ha : g d.t.a = 0) :
    g d.t.u * coeff i t.H + g d.s.u * shifted (2*d.t.f+i) d.s.p s.H +
    g (d.t.a*d.s.a) * (2*coeff i t.G) = 0 := by
  have e := d.relative_coeff t s g hg (2*d.t.f+i)
  obtain ⟨p,q⟩ := d.orders c
  have ds : d.t.f ∣ d.s.p := by rcases q with h|h <;> rw [h] <;> simp
  have tm := d.times
  have l : 2*d.t.f ≤ d.s.p := by omega
  have hd : d.t.f ∣ 2*d.t.f := by simp
  rw [ha,zero_mul,zero_add,p,shifted_self,shifted_self,
    z.product w.tg w.sg t.g s.g,w.first z c,←two_mul,
    z.shifted_away _ _ (by omega) hd (dvd_add hd dvd_rfl) (w.th.mul w.sg),
    z.shifted_away _ _ (by omega) hd (dvd_add dvd_rfl ds) (w.tg.mul w.sh),
    z.shifted_away _ _ (by omega) hd (dvd_add hd ds) (w.th.mul w.sh)] at e
  simpa only [mul_zero,add_zero] using e

end Block
end DiceCrossing
