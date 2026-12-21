module

public import LightLabel.Binary

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

open LaurentPolynomial

theorem shift_coeff (f : Poly) (m i : ℤ) : (T m*f).coeff i = f.coeff (i-m) := by
  rw [T,AddMonoidAlgebra.coeff_single_mul_apply,one_mul,show -m+i=i-m by omega]

theorem scale_coeff (f : Poly) (z i : ℤ) : (C z*f).coeff i = z * f.coeff i := by
  rw [← single_eq_C,AddMonoidAlgebra.coeff_single_mul_apply,neg_zero,zero_add]

theorem add_coeff (f g : Poly) (i : ℤ) : (f+g).coeff i = f.coeff i + g.coeff i := by
  simp

theorem sum_coeff {ι : Type} (s : Finset ι) (f : ι → Poly) (i : ℤ) :
    (∑ j ∈ s, f j).coeff i = ∑ j ∈ s, (f j).coeff i := by
  simp only [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]

def pattern (s : Finset ℤ) : Poly := ∑ u ∈ s, T u

theorem pattern_mul (s : Finset ℤ) (f : Poly) (i : ℤ) :
    (pattern s*f).coeff i = ∑ u ∈ s, f.coeff (i-u) := by
  simp only [pattern,sum_mul,sum_coeff,shift_coeff]

theorem pattern_coeff (s : Finset ℤ) (i : ℤ) :
    (pattern s).coeff i = if i ∈ s then 1 else 0 := by
  simp [pattern]

namespace Table
variable (D : Table)

def Ux := pattern D.U
def p (j : ℕ) : Poly := ∑ i ∈ D.S, C (D.P j i)*T i
def sg : Poly := ∑ j ∈ range D.d, C (D.e (j+1))*D.p j
def cx : Poly := D.Ux*D.p 0 + T D.t*D.sg

theorem p_at {j : ℕ} (hj : j < D.d) (i : ℤ) : (D.p j).coeff i = D.P j i := by
  simp only [p,sum_coeff,scale_coeff,T_apply,mul_ite,mul_one,mul_zero,sum_ite_eq']
  split
  · rfl
  · rename_i hi
    have hz := le_of_not_gt (mt (D.support i).mpr hi)
    exact (D.P_zero (le_antisymm hz (D.bounds i).1) hj).symm

theorem sg_at (i : ℤ) : D.sg.coeff i = D.Sg i := by
  rw [sg,sum_coeff,Sg,sigma]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [scale_coeff,D.p_at (mem_range.mp hj)]
  rfl

theorem c_at (i : ℤ) : D.cx.coeff i = D.bit i := by
  have := D.two_le
  rw [cx,add_coeff,shift_coeff,D.sg_at,Ux,pattern_mul]
  simp_rw [D.p_at (j:=0) (by omega)]
  rw [D.first_eq,sub_add_cancel]

theorem cx_binary : Binary D.cx := by
  intro i
  rw [D.c_at]
  exact D.bit_cases _

theorem p_step {j : ℕ} (hj : j+1 < D.d) :
    D.Ux*D.p (j+1) = T D.t*D.p j := by
  apply LaurentPolynomial.ext
  intro i
  rw [Ux,pattern_mul,shift_coeff,D.p_at (j:=j) (by omega)]
  simp_rw [D.p_at hj]
  exact D.step _ _ hj

end Table

end LightLabel
