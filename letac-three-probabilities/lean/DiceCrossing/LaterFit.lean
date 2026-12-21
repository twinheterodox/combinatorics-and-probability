module

public import DiceCrossing.Numerator

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

namespace Later

open Together Tri Polynomial

def vTop {R : Type} [CommRing R] (e s : Row) (x : R) :=
    rest s x - (s.r+(1-x))*rest e x

def condition {R : Type} [CommRing R] (e s w : Row) (x : R) :=
    w.mass x (rest e x) (vTop e s x) - 1

def pick (e s : Row) (t : Tri) : Plate :=
  let U := residual e
  let V := (residual s).sub (t.times ((num s.r).add b) U)
  ⟨t,1,U,V⟩

def drop (e s w : Row) :=
  Interpolation.check (condition e s w) fun t =>
    let p := pick e s t
    decide (p.v.m = 0) || !(p.permits fun r => decide (r.z=1))

theorem fits {a : ℝ} {t : Tri} (h : Law a t) (e s w : Row) (hz : condition e s w a = 0) :
    Interpolation.Fits t (condition e s w) := by
  have z : aeval a (condition e s w (X:ℤ[X])) = 0 := by
    simpa [condition,vTop,rest,Row.mass] using hz
  intro n
  simpa [condition,vTop,rest,Row.mass] using h.divides z n

theorem at_pick {a : ℝ} {t : Tri} (h : Law a t) (e s : Row) :
    (pick e s t).At a (rest e a) (vTop e s a) := by
  refine ⟨h,one_ne_zero,?_,?_⟩
  · simp [pick,eval_residual]
  simp [pick,ev_times h,eval_residual,vTop]

end Later
end DiceCrossing
