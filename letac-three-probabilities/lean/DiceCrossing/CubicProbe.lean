module

public import DiceCrossing.Fourth

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls
variable {A B : Die} {a b : ℝ}

theorem next_probe (ha : free a) (hb : a+b=1) (hh : high a) :
    ∃ g : Probe, g 1 = 0 ∧ g a = 0 ∧ g (a*b) = 0 ∧ g (a*(a*b)) ≠ 0 := by
  obtain ⟨_,f,_,hf,_,hf',hfab⟩ := pick_probes ha hb
  by_contra! h
  let q := f (a*(a*b))/f (a*b)
  have eq : affine a (a*(a*b)-q • (a*b)) := by
    apply dual
    intro g hg hg'
    have e := h (g - (g (a*b)/f (a*b)) • f)
      (by simp [hf,hg]) (by simp [hf',hg']) (by simp [hfab])
    simp only [map_sub,map_smul,smul_eq_mul,q,LinearMap.sub_apply,LinearMap.smul_apply] at e ⊢
    linear_combination e
  obtain ⟨r,s,he⟩ := eq
  rw [Rat.smul_def,show b=1-a by linarith] at he
  exact one_ne_zero (hh r (s+q) (-q-1) 1 (by push_cast; linarith))

structure CubicProbe (a b : ℝ) where
  g : Probe
  one : g 1 = 0
  first : g a = 0
  prod : g (a*b) = 0
  third : g (a*(a*b)) ≠ 0

namespace CubicProbe
variable (c : CubicProbe a b)

theorem sq (hb : a+b=1) : c.g (a*a) = 0 := by
  rw [show a*a=a-a*b by linear_combination a*hb,map_sub,c.first,c.prod,sub_zero]

theorem right (hb : a+b=1) (x : ℝ) : c.g (x*b) = c.g x - c.g (a*x) := by
  rw [show x*b=x-a*x by linear_combination x*hb,map_sub]

end CubicProbe

namespace Deal
variable (d : Deal A B)

theorem probe (hh : high d.t.a) : Nonempty (CubicProbe d.t.a d.s.a) := by
  obtain ⟨g,hg,ha,hp,ht⟩ := next_probe d.three_powers d.sum hh
  exact ⟨⟨g,hg,ha,hp,ht⟩⟩

theorem projected (g : Probe) (hg : g 1 = 0) (ha : g d.t.a = 0) (n : ℕ) :
    cell A B d.t.u 1 n * g d.t.u + cell A B 1 d.s.u n * g d.s.u +
    cell A B d.t.a d.s.a n * g (d.t.a*d.s.a) + cell A B d.t.u d.s.a n * g (d.t.u*d.s.a) +
    cell A B d.t.a d.s.u n * g (d.t.a*d.s.u) + cell A B d.t.u d.s.u n * g (d.t.u*d.s.u) = 0 := by
  obtain ⟨r,s,e⟩ := d.coeff n
  have eq := congrArg g e
  rw [←mul_one (r:ℝ)] at eq
  simpa only [←Rat.smul_def,map_add,map_smul,smul_eq_mul,hg,ha,mul_zero,zero_add,map_zero] using eq

theorem projSquare (g : Probe) (hg : g 1 = 0) (ha : g d.t.a = 0) :
    cell A B d.t.u 1 (2*d.t.f) * g d.t.u + cell A B 1 d.s.u (2*d.t.f) * g d.s.u +
    g (d.t.a*d.s.a) = 0 := by
  obtain ⟨r,s,e⟩ := d.squareRow
  have eq := congrArg g e
  rw [←mul_one (r:ℝ)] at eq
  simpa only [←Rat.smul_def,map_add,map_smul,smul_eq_mul,hg,ha,mul_zero,zero_add,map_zero] using eq

end Deal
end DiceCrossing
