module

public import LightLabel.Low

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

open LaurentPolynomial

def Starts (f : Poly) (k : ℤ) := ∀ i : ℤ, i < k → f.coeff i = 0

theorem Starts.mul {f g : Poly} {k : ℤ} (hf : Starts f k) (hg : Low g) :
    Starts (f*g) k := by
  intro i hi
  rw [AddMonoidAlgebra.coeff_mul_apply_left,Finsupp.sum]
  refine sum_eq_zero fun j hj ↦ ?_
  have hn := Finsupp.mem_support_iff.mp hj
  have hj' : k ≤ j := le_of_not_gt (fun h ↦ hn (hf j h))
  rw [hg _ (by omega),mul_zero]

theorem Starts.entry {f g : Poly} {k : ℤ} (hf : Starts f k) (hg : Low g) :
    (f*g).coeff k = f.coeff k*g.coeff 0 := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left,Finsupp.sum,sum_eq_single k]
  · simp
  · intro j hj he
    have hn := Finsupp.mem_support_iff.mp hj
    have hj' : k ≤ j := le_of_not_gt (fun h ↦ hn (hf j h))
    rw [hg _ (by omega),mul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h,zero_mul]

theorem Low.unitPow {f : Poly} (hf : Low f) (h : f.coeff 0 = 1) (n : ℕ) :
    (f^n).coeff 0 = 1 := by
  induction n with
  | zero => rw [pow_zero,← T_zero,T_apply,ite_eq_left rfl]
  | succ n ih => rw [pow_succ,(hf.pow n).atZero hf,h,ih,one_mul]

theorem first_diff {f g : Poly} {k : ℤ} (hf : Low f) (hg : Low g)
    (hf₀ : f.coeff 0 = 1) (hg₀ : g.coeff 0 = 1) (h : Starts (f-g) k) (n : ℕ) :
    Starts (f^n-g^n) k ∧ (f^n-g^n).coeff k = ↑n * (f-g).coeff k := by
  induction n with
  | zero => simp [Starts]
  | succ n ih =>
    have he : f^(n+1)-g^(n+1)=(f^n-g^n)*f + (f-g)*g^n := by ring
    rw [he]
    refine ⟨fun i hi ↦ ?_,?_⟩
    · rw [add_coeff,(ih.1.mul hf) i hi,(h.mul (hg.pow _)) i hi,zero_add]
    · rw [add_coeff,ih.1.entry hf,h.entry (hg.pow n),hg.unitPow hg₀,hf₀,ih.2]
      push_cast
      ring

namespace Table
variable (D : Table)

theorem J_early (i : ℤ) (hi : i < D.m-D.t) :
    D.J.coeff i = (D.starU^D.d*D.H).coeff i := by
  rw [J,norm,add_mul,add_coeff,sum_mul,sum_coeff]
  suffices hs : (∑ j ∈ range D.d,
      (C (D.e (j+1))*T (D.m-D.t)^(j+1)*D.starU^(D.d-1-j)*D.H).coeff i) = 0 by
    rw [hs,add_zero]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [mul_assoc,mul_assoc,scale_coeff,T_pow,shift_coeff]
  have hu : Low D.starU := by rw [D.flip_pattern]; exact D.flip.U_low
  have hpos : 0 < D.m-D.t := by have := D.light.2.1; omega
  rw [((hu.pow _).mul D.H_low) _ (by push_cast; nlinarith),mul_zero]

theorem early_diff {k : ℤ} (hk : k < D.m-D.t) (h : Starts (D.starU-D.Ux) k) :
    D.J.coeff k = (D.Ux*D.p 0).coeff k +
      D.d * (D.starU.coeff k-D.Ux.coeff k) := by
  have hd := D.two_le
  have he := first_diff (f:=D.starU) (g:=D.Ux)
    (by rw [D.flip_pattern]; exact D.flip.U_low) D.U_low
    (by rw [D.flip_pattern]; exact D.flip.U_zero) D.U_zero h D.d
  have hx := he.1.entry D.H_low
  rw [sub_mul,he.2,D.H_zero,mul_one] at hx
  rw [D.J_early k hk,D.p_R 0,D.R_H _ (by omega),pow_zero,one_mul,
    Nat.sub_zero,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
  simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply] at hx
  omega

end Table

end LightLabel
