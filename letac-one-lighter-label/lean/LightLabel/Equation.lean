module

public import LightLabel.Slices

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

open LaurentPolynomial

def toll (j i : ℕ) :=
  (D.column D.cx D.sg (j-i)).coeff (j*D.t-i*D.s) -
  (D.column D.J (D.V D.s) (j-i)).coeff (j*D.t-i*D.t)

theorem filtered (ht : D.t < D.s) {j : ℕ} (hj : j ≤ D.d) (hj' : 0 < j) :
    D.e j = ∑ i ∈ range j, D.e i * D.toll j i := by
  have he := D.balance ht hj
  simp only [batch,sum_coeff,staged,mul_assoc,scale_coeff,shift_coeff] at he
  have hn : (∑ i ∈ range (D.d+1), D.e i * D.toll j i) = 0 := by
    simp only [toll,mul_sub,sum_sub_distrib,he,sub_self]
  have heq : ∀ i, j < i → D.toll j i = 0 := by
    intro i hi
    have ht' := mul_lt_mul_of_pos_right (show (j:ℤ) < i by omega) D.tpos
    have hs := mul_lt_mul_of_pos_left ht (show 0 < (i:ℤ) by omega)
    rw [toll,show j-i=0 by omega,column,column,← T_zero,T_apply,T_apply,
      ite_eq_right (by omega),ite_eq_right (by omega),sub_self]
  have hz : D.toll j j = -1 := by
    have hs := mul_lt_mul_of_pos_left ht (show 0 < (j:ℤ) by omega)
    rw [toll,Nat.sub_self,column,column,← T_zero,T_apply,T_apply,
      ite_eq_right (by omega),ite_eq_left (by omega)]
    norm_num
  rw [← sum_subset (s₁:=range (j+1)) (range_mono (by omega)) (by
    intro i _ hi
    rw [heq i (by simp at hi;omega),mul_zero]),sum_range_succ,hz] at hn
  linarith

theorem top4 (ht : D.t < D.s) : |D.e 4| ≤ (D.U.card:ℤ)+1 := by
  obtain ⟨h,hb⟩ := D.departure ht
  have hh := hb.big
  by_cases h' : h=3
  · subst h
    have he := (D.readings ht hb).1
    have hd : 3 < D.d := by have := D.deg_five;omega
    have hm := D.mult_bit 3 hd
    norm_num [jump,E,hd,D.coeffs.2.2] at he
    norm_num at hm
    rw [show 4*D.t-D.t=3*D.t by ring,hm] at he
    have hs : |∑ u ∈ D.U, D.Z (4*D.t-u)| ≤ (D.U.card:ℤ) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa using (sum_le_sum (s:=D.U) (f:=fun u => |D.Z (4*D.t-u)|) (g:=fun _ => (1:ℤ))
        (fun u _ => by
          have := D.bit_cases (4*D.t-u)
          have := D.J_binary (4*D.t-u)
          rw [Z,abs_le]
          omega))
    have := D.J_binary (4*D.t-D.s)
    rw [abs_le] at hs ⊢
    omega
  · have he := hb.earlier 2 (by omega)
    have hd : 3 < D.d := by have := D.deg_five;omega
    norm_num [jump,hd,D.coeffs.2.2] at he
    rw [abs_le]
    omega
end Table
end LightLabel
