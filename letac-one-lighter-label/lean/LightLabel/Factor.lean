module

public import LightLabel.Rows

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

open LaurentPolynomial

theorem T_cancel (t : ℤ) : (T t:Poly)*T (-t) = 1 := by
  rw [← T_add,add_neg_cancel,T_zero]

namespace Table
variable (D : Table)

def R (j : ℕ) := T (-D.t)^j * D.p j
def H := D.R (D.d-1)

theorem R_step {j : ℕ} (hj : j+1 < D.d) :
    D.Ux*D.R (j+1) = D.R j := by
  rw [R,R,pow_succ]
  calc
    _ = T (-D.t)^j*T (-D.t)*(D.Ux*D.p (j+1)) := by ring
    _ = T (-D.t)^j*(T D.t*T (-D.t))*D.p j := by rw [D.p_step hj]; ring
    _ = _ := by rw [T_cancel,mul_one]

theorem p_R (j : ℕ) : D.p j = T D.t^j*D.R j := by
  rw [R,← mul_assoc,← mul_pow,T_cancel,one_pow,one_mul]

theorem R_H (j : ℕ) (hj : j < D.d) : D.R j = D.Ux^(D.d-1-j)*D.H := by
  induction j using (measure fun i ↦ D.d-1-i).wf.induction with
  | h j ih =>
    by_cases he : j+1 < D.d
    · rw [← D.R_step he,ih (j+1) (show D.d-1-(j+1) < D.d-1-j by omega) he,
        show D.d-1-j = D.d-1-(j+1)+1 by omega,pow_succ',mul_assoc]
    · rw [show D.d-1-j=0 by omega,pow_zero,one_mul,H,show D.d-1=j by omega]

def norm (v : Poly) (r : ℤ) : Poly :=
  v^D.d + ∑ j ∈ range D.d, C (D.e (j+1))*T r^(j+1)*v^(D.d-1-j)

theorem factor : D.cx = D.norm D.Ux D.t*D.H := by
  have hd := D.two_le
  rw [cx,norm,sg,add_mul,mul_sum,sum_mul]
  congr 1
  · rw [D.p_R 0,D.R_H _ (by omega),pow_zero,one_mul,Nat.sub_zero,
      ← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
  · refine sum_congr rfl fun j hj ↦ ?_
    rw [D.p_R j,D.R_H j (mem_range.mp hj),pow_succ]
    ring

def starU := T D.m * invert D.Ux

theorem flip_pattern : D.starU = D.flip.Ux := by
  change T D.m * invert (∑ u ∈ D.U, T u) =
    ∑ v ∈ D.U.image (fun u ↦ D.m-u), T v
  rw [map_sum,mul_sum,sum_image (by intro u _ v _ h; dsimp at h; omega)]
  simp only [invert_T,T_sub]

theorem rev_norm :
    T D.m^D.d * invert (D.norm D.Ux D.t) = D.norm D.starU (D.m-D.t) := by
  simp only [norm,map_add,map_pow,map_sum,map_mul,invert_C,invert_T,mul_add,mul_sum,starU,
    T_sub]
  congr 1
  · rw [mul_pow]
  · refine sum_congr rfl fun j hj ↦ ?_
    have := mem_range.mp hj
    have hp : (T D.m : Poly)^D.d = T D.m^(j+1)*T D.m^(D.d-1-j) := by
      rw [← pow_add,show j+1+(D.d-1-j)=D.d by omega]
    rw [hp,mul_pow,mul_pow]
    ring

def J := D.norm D.starU (D.m-D.t) * D.H

theorem J_binary : Binary D.J := by
  have h := D.cx_binary
  rw [D.factor] at h
  rw [J,← D.rev_norm,T_pow]
  exact reverse_factor _ _ h _

end Table

end LightLabel
