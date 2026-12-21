module

public import DiceCrossing.LaterTest

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

namespace Tri

def quotient (p : Tri) (n : ℤ) : Tri := ⟨p.k/n,p.l/n,p.m/n⟩

def test (p : Tri) (n : ℤ) (f : Tri → Bool) : Bool :=
  let t := p.quotient n
  if n=0 then false
  else if p = sc n t ∧ t.cubic 0 < 0 ∧ 0 < t.cubic 1 then f t else true

theorem recover {a : ℝ} {t : Tri} (h : Law a t) {n : ℤ} {p : Tri} {f : Tri → Bool}
    (e : p.eval a+n*a^3=0) (hn : n ≠ 0) (hc : p.test n f = true) : f t = true := by
  have hp : p = sc n t := by
    apply exactness h
    rw [ev_sc]
    have v := h.root
    unfold root at v
    linear_combination e - (n:ℝ)*v
  have a0 : t.cubic 0 < 0 := h.sign 0
  have a1 : 0 < t.cubic 1 := h.sign 1
  have r : p.quotient n = t := by
    rw [hp]
    simp [quotient,sc,Int.mul_ediv_cancel_left _ hn]
  simpa only [test,r,ite_false,ite_true,hn,show (p = sc n t) = True from eq_true hp,a0,a1,and_self] using hc
end Tri

namespace Plate
open Letac Letac.Rolls
def check (p : Plate) (f : Plate → Bool) :=
  decide (p.u.m=0 ∨ p.v.m=0) || f p

theorem run {p : Plate} {a u v : ℝ} (h : p.At a u v) (hu : ¬ affine a u)
    (hv : ¬ affine (1-a) v) {f : Plate → Bool} (e : p.check f = true) : f p = true := by
  have hd : (p.d:ℝ) ≠ 0 := by exact_mod_cast h.den
  simp only [check,Bool.or_eq_true,decide_eq_true_eq] at e
  rcases e with (l|r)|e
  · apply (hu _).elim
    refine ⟨(p.u.k:ℚ)/p.d,(p.u.l:ℚ)/p.d,?_⟩
    have eq := h.left
    rw [Tri.eval,l] at eq
    push_cast at *
    field_simp
    linarith
  · apply (hv _).elim
    refine ⟨((p.v.k:ℚ)+p.v.l)/p.d,-(p.v.l:ℚ)/p.d,?_⟩
    have eq := h.right
    rw [Tri.eval,r] at eq
    push_cast at *
    field_simp
    linarith
  exact e
end Plate
end DiceCrossing
