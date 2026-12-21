module

public import LightLabel.Positions

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

open LaurentPolynomial

def atOne : Poly →+* ℤ := eval₂ (RingHom.id ℤ) 1

def mass := ∑ i ∈ D.S, D.b i

def count := (D.U.card : ℝ)

def N := D.count^D.d + ∑ j ∈ range D.d, (D.e (j+1):ℝ) * D.count^(D.d-1-j)

theorem mass_pos : 0 < D.mass :=
  sum_pos (fun i hi => (D.support i).mp hi)
    ⟨0,(D.support 0).mpr (by rw [D.start];norm_num)⟩

theorem mass_read : D.mass = (atOne D.H:ℝ) *
    ∑ j ∈ range D.d, D.q j * D.count^(D.d-1-j) := by
  have he (j : ℕ) (hj : j < D.d) :
      (∑ i ∈ D.S, D.P j i) = (D.U.card:ℤ)^(D.d-1-j)*atOne D.H := by
    have := congrArg atOne ((D.p_R j).trans (congrArg (T D.t^j * ·) (D.R_H j hj)))
    simpa [atOne,p,Ux,pattern] using this
  unfold mass
  simp_rw [← D.eval_coords]
  rw [← D.read_sum,read,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Finset.sum_apply]
  change ((∑ i ∈ D.S, D.P j i:ℤ):ℝ)*D.q j = _
  rw [he j (mem_range.mp hj)]
  unfold count
  push_cast
  ring

theorem mass_eq : (D.count+D.a)*D.mass = D.N*(atOne D.H:ℝ) := by
  let f (j : ℕ) := D.q j * D.count^(D.d-j)
  have eq : D.count * (∑ j ∈ range D.d, D.q j * D.count^(D.d-1-j)) =
      (∑ j ∈ range D.d, D.q (j+1) * D.count^(D.d-1-j)) + D.count^D.d := by
    have h := sum_range_sub f D.d
    rw [sum_sub_distrib] at h
    have hh : (∑ j ∈ range D.d, f j) =
        D.count * (∑ j ∈ range D.d, D.q j * D.count^(D.d-1-j)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      unfold f
      rw [show D.d-j=D.d-1-j+1 by omega,pow_succ]
      ring
    rw [← hh]
    rw [show f D.d = 0 by simp [f,D.q_end],show f 0 = D.count^D.d by simp [f,q]] at h
    have hi : (∑ j ∈ range D.d, D.q (j+1) * D.count^(D.d-1-j)) =
        ∑ j ∈ range D.d, f (j+1) := by
      refine sum_congr rfl fun j _ => ?_
      unfold f
      rw [show D.d-1-j=D.d-(j+1) by omega]
    rw [hi]
    linarith
  rw [D.mass_read,N]
  simp only [q] at eq
  rw [sum_congr (s₂:=range D.d) rfl (fun j (_ : j ∈ range D.d) =>
    show ((D.e (j+1):ℝ)-D.a*D.q j)*D.count^(D.d-1-j) = _ by rw [sub_mul,mul_assoc]),
    sum_sub_distrib,← mul_sum] at eq
  linear_combination (atOne D.H:ℝ) * eq
end Table
end LightLabel
