module

public import DiceCrossing.Plates

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

namespace Together

variable {R : Type} [CommRing R]

def rest (s : Row) (x : R) := 1-(s.i*x+s.j*(1-x)+s.k*(x*(1-x)))
def den (s : Row) (x : R) := 1-x+s.r-(x+s.y)
def topU (e s : Row) (x : R) := rest s x-(x+s.y)*rest e x
def topV (e s : Row) (x : R) := den s x*rest e x-topU e s x

def eqn (e s w : Row) (x : R) :=
  let u := topU e s x
  let v := topV e s x
  let d := den s x
  (-rest w x)*d^2+((w.r+w.l*(1-x))*u+(w.y+w.g*x)*v)*d+w.z*u*v

def shape (e s : Row) := e.r=1 ∧ e.y=1 ∧ e.l=0 ∧ e.g=0 ∧ e.z=0 ∧
    s.l=1 ∧ s.g=1 ∧ s.z=0

variable {a u v : ℝ} {e s w : Row}

theorem solve (he : e.mass a u v = 1) (hs : s.mass a u v = 1) (c : shape e s) :
    topU e s a = den s a*u ∧ topV e s a = den s a*v := by
  obtain ⟨r,y,l,g,z,L,G,Z⟩ := c
  simp only [Row.mass,r,y,l,g,z,L,G,Z,Nat.cast_one,Nat.cast_zero] at he hs
  unfold topV topU den rest
  constructor
  · linear_combination (a+s.y)*he - hs
  · linear_combination -(1-a+s.r)*he + hs

theorem zero (he : e.mass a u v = 1) (hs : s.mass a u v = 1) (hw : w.mass a u v = 1)
    (c : shape e s) : eqn e s w a = 0 := by
  obtain ⟨hu,hv⟩ := solve he hs c
  simp only [eqn,hu,hv,rest]
  unfold Row.mass at hw
  linear_combination (den s a)^2*hw

open Polynomial
theorem fits {t : Tri} (h : Law a t) (e s w : Row) (hz : eqn e s w a = 0) :
    Interpolation.Fits t (eqn e s w) := by
  have z : aeval a (eqn e s w (X:ℤ[X])) = 0 := by
    simpa [eqn,rest,topU,topV,den] using hz
  intro n
  simpa [eqn,rest,topU,topV,den] using h.divides z n
end Together
end DiceCrossing
