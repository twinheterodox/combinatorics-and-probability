module

public import LightLabel.Factor

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

open LaurentPolynomial

def Low (f : Poly) := ∀ i : ℤ, i < 0 → f.coeff i = 0

theorem Low.mul {f g : Poly} (hf : Low f) (hg : Low g) : Low (f*g) := by
  intro i hi
  rw [AddMonoidAlgebra.coeff_mul_apply_left,Finsupp.sum]
  refine sum_eq_zero fun j hj ↦ ?_
  have hn := Finsupp.mem_support_iff.mp hj
  have hj' : 0 ≤ j := le_of_not_gt (fun h ↦ hn (hf j h))
  rw [hg _ (by omega),mul_zero]

theorem Low.pow {f : Poly} (hf : Low f) (n : ℕ) : Low (f^n) := by
  induction n with
  | zero =>
    intro i hi
    rw [pow_zero,← T_zero,T_apply,ite_eq_right (by omega)]
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem Low.atZero {f g : Poly} (hf : Low f) (hg : Low g) :
    (f*g).coeff 0 = f.coeff 0*g.coeff 0 := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left,Finsupp.sum,sum_eq_single 0]
  · simp
  · intro j hj he
    have hn := Finsupp.mem_support_iff.mp hj
    have hj' : 0 ≤ j := le_of_not_gt (fun h ↦ hn (hf j h))
    rw [hg _ (by omega),mul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h,zero_mul]

namespace Table
variable (D : Table)

theorem U_low : Low D.Ux := by
  intro i hi
  rw [Ux,pattern_coeff,ite_eq_right (fun hu ↦ hi.not_ge (D.first _ hu))]

theorem U_zero : D.Ux.coeff 0 = 1 := by
  rw [Ux,pattern_coeff,ite_eq_left D.zero]

theorem p_low (j : ℕ) (hj : j < D.d) :
    ∀ i : ℤ, i < (j:ℤ)*D.t → (D.p j).coeff i = 0 := by
  induction j with
  | zero =>
    intro i hi
    rw [D.p_at hj]
    exact D.P_zero (D.neg i (by simpa using hi)) hj
  | succ j ih =>
    intro i
    induction i using (measure Int.toNat).wf.induction with
    | h i hi =>
      intro he
      by_cases hneg : i < 0
      · rw [D.p_at hj]
        exact D.P_zero (D.neg i hneg) hj
      have ht := congrArg (fun f : Poly ↦ f.coeff i) (D.p_step hj)
      rw [Ux,pattern_mul,shift_coeff,ih (by omega) _ (by push_cast at he; nlinarith),
        sum_eq_single_of_mem 0 D.zero,sub_zero] at ht
      · exact ht
      intro u hu hn
      have h₀ := D.first _ hu
      by_cases hneg' : i-u < 0
      · rw [D.p_at hj]
        exact D.P_zero (D.neg _ hneg') hj
      exact hi _ (show (i-u).toNat < i.toNat by omega) (by omega)

theorem R_low {j : ℕ} (hj : j < D.d) : Low (D.R j) := by
  intro i hi
  rw [R,T_pow,shift_coeff]
  exact D.p_low j hj _ (by rw [mul_neg]; omega)

theorem H_low : Low D.H := by
  have := D.two_le
  exact D.R_low (by omega)

theorem R_zero (j : ℕ) (hj : j < D.d) : (D.R j).coeff 0 = 1 := by
  induction j with
  | zero => rw [R,pow_zero,one_mul,D.p_at hj,D.P_one D.start]
  | succ j ih =>
    have h := ih (by omega)
    rw [← D.R_step hj,D.U_low.atZero (D.R_low hj),D.U_zero,one_mul] at h
    exact h

theorem H_zero : D.H.coeff 0 = 1 := by
  have := D.two_le
  exact D.R_zero _ (by omega)

theorem multiples {j : ℕ} (hj : j < D.d) : 0 < D.b (j*D.t) := by
  refine lt_of_le_of_ne (D.bounds _).1 fun h ↦ ?_
  have hz := D.P_zero h.symm hj
  rw [← D.p_at hj,D.p_R j,T_pow,shift_coeff,sub_self,D.R_zero j hj] at hz
  exact one_ne_zero hz

end Table

end LightLabel
