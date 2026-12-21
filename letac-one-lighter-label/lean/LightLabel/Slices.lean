module

public import LightLabel.Multiply

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem left_short {i : ℤ} (hi : i < D.t) : D.sg.coeff i = D.P 0 i := by
  have := D.two_le
  rw [D.sg_at,D.sg_short i 1 (by omega) (by simpa)]
  simp [D.coeffs.1]

theorem right_short {i : ℤ} (hi : i < D.s) : (D.V D.s).coeff i = D.P 0 i := by
  rw [D.V_s_coeff,D.K_first D.coeffs.1 (by omega),add_sub_cancel_left]

theorem left_slice (ht : D.t < D.s) : D.Slice D.cx D.sg := by
  refine ⟨D.cx_binary,D.V_t ▸ D.V_low D.tpos,
    (D.left_short D.tpos).trans (D.P_one D.start),?_⟩
  obtain ⟨h,hh⟩ := D.departure ht
  intro i hi
  have he := D.sum_Sg ht hh i (by nlinarith [D.tpos,show (3:ℤ) ≤ h by exact_mod_cast hh.big])
  rw [Ux]
  simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,pattern_mul,D.sg_at,D.c_at,he,sub_self]

theorem right_slice (ht : D.t < D.s) : D.Slice D.J (D.V D.s) := by
  refine ⟨D.J_binary,D.V_low D.spos,
    (D.right_short D.spos).trans (D.P_one D.start),?_⟩
  obtain ⟨h,hh⟩ := D.departure ht
  intro i hi
  have he := D.sum_rev ht hh i (by nlinarith [D.tpos,show (3:ℤ) ≤ h by exact_mod_cast hh.big])
  unfold rev at he
  rw [Ux]
  simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,pattern_mul,he,sub_self]

def batch (P W : Poly) (y : ℤ) (j : ℕ) :=
  ∑ i ∈ range (D.d+1), D.staged P W y j i

theorem combined {P W : Poly} (h : D.Slice P W) {y : ℤ} (hy : D.t ≤ y)
    {j : ℕ} (hj : j ≤ D.d) :
    Starts (D.batch P W y j * D.Ux^(D.d+5-j) - D.norm D.Ux y * (D.X^3*P))
      (j*D.t+1) := by
  intro i hi
  rw [batch,D.norm_sum,sum_mul,sum_mul,← sum_sub_distrib,sum_coeff]
  exact sum_eq_zero fun k hk => D.each_stage h hy hj
    (Nat.le_of_lt_succ (mem_range.mp hk)) _ hi

theorem balance (ht : D.t < D.s) {j : ℕ} (hj : j ≤ D.d) :
    (D.batch D.cx D.sg D.s j).coeff (j*D.t) = (D.batch D.J (D.V D.s) D.t j).coeff (j*D.t) := by
  have hl := D.combined (D.left_slice ht) ht.le hj
  have hr := D.combined (D.right_slice ht) le_rfl hj
  have he : D.norm D.Ux D.s * (D.X^3*D.cx) = D.norm D.Ux D.t * (D.X^3*D.J) := by
    rw [← D.Q_s,D.Q_norm,D.factor]
    ring
  rw [he] at hl
  have hh := hl.add hr.neg
  rw [← sub_eq_add_neg,sub_sub_sub_cancel_right,← sub_mul] at hh
  have h := hh.cancel (D.U_low.pow _) (D.U_low.unitPow D.U_zero _) (j*D.t) (by omega)
  simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply] at h
  exact sub_eq_zero.mp h
end Table
end LightLabel
