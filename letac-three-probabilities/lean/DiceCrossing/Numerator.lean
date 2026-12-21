module

public import DiceCrossing.Together

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

namespace Together
open Tri

def residual (s : Row) := unit.sub (((sc s.i x).add (sc s.j b)).add (sc s.k w))

theorem eval_residual (s : Row) (a : ℝ) : (residual s).eval a = rest s a := by
  simp [residual,rest]

def numerator (e s : Row) (t : Tri) :=
  (residual s).sub (((t.step (residual e))).add (sc s.y (residual e)))
def other (e s : Row) (t : Tri) :=
  ((t.times ((b.add (num s.r)).sub (x.add (num s.y))) (residual e))).sub (numerator e s t)

def excluded (e s w : Row) :=
  Interpolation.check (eqn e s w) fun t =>
    decide (numerator e s t = num 0 ∨ other e s t = num 0)

variable {a u v : ℝ} {t : Tri} {e s w : Row}

theorem impossible (h : Law a t) (hu : 0<u) (hv : 0<v) (he : e.mass a u v = 1)
    (hs : s.mass a u v = 1) (hw : w.mass a u v = 1) (c : shape e s)
    (hx : excluded e s w = true) : False := by
  have n : den s a ≠ 0 := by
    intro z
    obtain ⟨_,l,_⟩ := h.lin (1+s.r-s.y) (-2) 0 (by
      unfold den at z; push_cast; linarith)
    norm_num at l
  have bad := of_decide_eq_true (Interpolation.correct h (fits h e s w (zero he hs hw c)) hx)
  obtain ⟨q,r⟩ := solve he hs c
  have h1 : (numerator e s t).eval a = den s a*u := by
    rw [←q]; simp [numerator,eval_residual,ev_step h,topU]; ring
  rcases bad with m|m
  · rw [m,ev_num,Int.cast_zero] at h1
    exact mul_ne_zero n hu.ne' h1.symm
  have h2 : (other e s t).eval a = den s a*v := by
    rw [←r,other,ev_sub,ev_times h,h1,←q,topV]; simp [eval_residual,den]
  rw [m,ev_num,Int.cast_zero] at h2
  exact mul_ne_zero n hv.ne' h2.symm

end Together
end DiceCrossing
