module

public import DiceCrossing.RootLaw

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Polynomial
variable {a : ℝ} {t : Tri}

namespace Law
variable (h : Law a t)
include h

theorem real_factor (x : ℝ) : ∃ y : ℝ, 0 < y ∧ t.eval x + x^3 = (x-a)*y := by
  obtain ⟨z,hz,he⟩ := h.complex
  have ha := h.root
  unfold Tri.root Tri.eval at ha
  have hv : (t.k:ℂ) + t.l*a + t.m*(a:ℂ)^2 + (a:ℂ)^3 = 0 := by exact_mod_cast ha
  have e : (z-a)*((t.l:ℂ)+t.m*(z+a)+z^2+z*a+(a:ℂ)^2)=0 := by
    linear_combination he - hv
  have hn : z-(a:ℂ) ≠ 0 := sub_ne_zero.mpr (fun u => hz (by rw [u,Complex.ofReal_im]))
  have er := congrArg Complex.re ((mul_eq_zero.mp e).resolve_left hn)
  have ei := congrArg Complex.im ((mul_eq_zero.mp e).resolve_left hn)
  simp [sq] at er ei
  have em : z.im*((t.m:ℝ)+a+2*z.re) = 0 := by linarith
  have m := (mul_eq_zero.mp em).resolve_left hz
  refine ⟨(x-z.re)^2+z.im^2,add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz),?_⟩
  unfold Tri.eval
  linear_combination ha + (x-a)*er + (x-a)*(x-z.re)*m

theorem sign (x : ℤ) : if 0 < x then 0 < t.cubic x else t.cubic x < 0 := by
  obtain ⟨y,hy,e⟩ := h.real_factor x
  have k : (t.cubic x:ℝ) = (x-a)*y := by
    rw [←e,Tri.cubic,Tri.eval]
    push_cast
    ring
  split
  next hx =>
    have hh : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    exact_mod_cast (show (0:ℝ) < t.cubic x by rw [k]; exact mul_pos (sub_pos.mpr (h.small.2.trans_le hh)) hy)
  next hx =>
    have hh : (x:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hx
    exact_mod_cast (show (t.cubic x:ℝ) < 0 by rw [k]; exact mul_neg_of_neg_of_pos (sub_neg.mpr (hh.trans_lt h.small.1)) hy)

theorem divides {p : ℤ[X]} (hp : aeval a p = 0) (x : ℤ) :
    t.cubic x ∣ eval x p := by
  rw [←Tri.eval_cubic,h.minimal]
  obtain ⟨q,he⟩ := minpoly.isIntegrallyClosed_dvd h.integ hp
  exact ⟨eval x q,by rw [he,eval_mul]⟩
end Law
end DiceCrossing
