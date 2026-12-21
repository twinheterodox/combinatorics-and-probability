module

public import DiceCrossing.FieldBound

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial

/-- The three coefficients below the leading monic term, in increasing order. -/
structure Tri where
  k : ℤ
  l : ℤ
  m : ℤ
  deriving DecidableEq

namespace Tri
variable (t : Tri)

def eval (x : ℝ) : ℝ := t.k + t.l*x + t.m*x^2

def cubic (x : ℤ) : ℤ := t.k+x*(t.l+x*(t.m+x))

def poly : ℤ[X] := C t.k + C t.l*X + C t.m*X^2 + X^3

def root (a : ℝ) := t.eval a + a^3 = 0

theorem eval_cubic (x : ℤ) : Polynomial.eval x t.poly = t.cubic x := by
  simp [poly,cubic]
  ring

theorem aeval_poly (x : ℝ) : aeval x t.poly = t.eval x + x^3 := by
  simp [poly,eval]

end Tri

structure Law (a : ℝ) (t : Tri) : Prop where
  small : 0 < a ∧ a < 1
  lin : free a
  integ : IsIntegral ℤ a
  minimal : t.poly = minpoly ℤ a
  root : t.root a
  complex : ∃ z : ℂ, z.im ≠ 0 ∧ (t.k:ℂ)+t.l*z+t.m*z^2+z^3 = 0

theorem Deal.law {A B : Die} (d : Deal A B) (ha : three A) (hb : three B) :
    ∃ t, Law d.t.a t := by
  have hd := (d.bases ha hb d.bound).1
  have hi := d.t.integ d.h
  rw [field,IntermediateField.adjoin.finrank hi.tower_top,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,
    (minpoly.monic hi).natDegree_map] at hd
  let p := minpoly ℤ d.t.a
  let t : Tri := ⟨p.coeff 0,p.coeff 1,p.coeff 2⟩
  have hm : p.coeff 3 = 1 := hd ▸ (minpoly.monic hi).coeff_natDegree
  have eq : t.poly = p := by
    rw [Polynomial.as_sum_range_C_mul_X_pow p,show p.natDegree = 3 from hd]
    simp [Tri.poly,t,sum_range_succ,hm]
  have hr : t.root d.t.a := by
    rw [Tri.root,←Tri.aeval_poly,eq]
    exact minpoly.aeval ..
  refine ⟨t,d.t.small,d.three_powers,hi,eq,hr,?_⟩
  obtain ⟨σ,hs⟩ := d.nonreal
  let w : d.field := ⟨d.t.a,d.gen⟩
  have he : (t.k:d.field)+t.l*w+t.m*w^2+w^3=0 := by
    apply d.field.val.injective
    simp only [map_add,map_mul,map_pow,map_intCast,map_zero]
    exact hr
  exact ⟨σ w,hs,by simpa only [map_add,map_mul,map_pow,map_intCast,map_zero] using congrArg σ he⟩

end DiceCrossing
