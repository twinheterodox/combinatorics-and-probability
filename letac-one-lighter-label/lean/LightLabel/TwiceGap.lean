module

public import LightLabel.Bounds

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem inner_two {u : ℤ} (hu : u ∈ D.U) (hn : u ≠ 0) (hl : u < 2*D.r) :
    u = D.r := by
  by_contra he
  have := D.next_two hu hn he
  omega

theorem inner_three (h₂ : 2*D.r ∈ D.U) {u : ℤ} (hu : u ∈ D.U) (hn : u ≠ 0)
    (hl : u < 3*D.r) : u = D.r ∨ u = 2*D.r := by
  by_cases h : u < 2*D.r
  · exact .inl (D.inner_two hu hn h)
  right
  by_contra he
  have := D.apart h₂ hu (by omega)
  omega

theorem unit_zero {u : ℤ} (hu : u ∈ D.U) (hn : u ≠ 0) : D.P 0 u = 0 := by
  apply D.P_zero (by simpa using D.diff D.zero hu hn.symm)
  have := D.two_le
  omega

theorem p_start {i : ℤ} (hi : i < 2*D.t) (hp : 0 < i)
    (hm : ∀ u ∈ D.U, u ≠ 0 → u < i → i-u ∈ D.U) :
    0 ≤ D.P 0 i := by
  by_cases hu : i ∈ D.U
  · rw [D.unit_zero hu hp.ne']
  have hd := D.two_le
  have he := D.first_eq i
  rw [sum_eq_single_of_mem 0 D.zero,sub_zero] at he
  · rw [he,D.sg_short _ 1 (by omega) (by norm_cast;omega),sum_range_one,
      Nat.zero_add,D.coeffs.1,one_mul]
    change 0 ≤ D.bit i-D.P 0 (i-D.t)
    rcases D.early_digit (i:=i-D.t) (by omega) with h|h
    · have := D.bit_cases i
      omega
    have h' := D.early (i:=i-D.t) (by omega)
    rw [h,Int.cast_one] at h'
    have := D.lit (i:=i-D.t) (by linarith)
    rw [add_sub_cancel] at this
    omega
  intro u hu' hn
  have hn' : u ≠ i := fun e ↦ hu (e ▸ hu')
  rcases lt_or_gt_of_ne hn' with h|h
  · exact D.unit_zero (hm u hu' hn h) (by omega)
  · exact D.P_zero (D.neg _ (by omega)) (by omega)

theorem U_two (f : Poly) (hf : Low f) :
    (D.Ux*f).coeff (2*D.r) = f.coeff (2*D.r)+f.coeff D.r+
      if 2*D.r ∈ D.U then f.coeff 0 else 0 := by
  have hp := D.r_pos
  let S := (D.U.erase 0).erase D.r
  have he : (∑ u ∈ S, f.coeff (2*D.r-u)) =
      ∑ u ∈ S, if u = 2*D.r then f.coeff 0 else 0 := by
    refine sum_congr rfl fun u hu ↦ ?_
    obtain ⟨hn,hm⟩ := mem_erase.mp hu
    obtain ⟨hn',hm⟩ := mem_erase.mp hm
    have := D.next_two hm hn' hn
    split
    · rename_i h;rw [h,sub_self]
    · exact hf _ (by omega)
  rw [Ux,pattern_mul,← add_sum_erase _ _ D.zero,sub_zero,← add_sum_erase _ _
    (mem_erase.mpr ⟨hp.ne',D.r_mem⟩),← add_assoc,show 2*D.r-D.r=D.r by omega,he,
    sum_ite_eq']
  simp [S,show 2*D.r ≠ 0 by omega,show 2*D.r ≠ D.r by omega]

theorem R_two {j : ℕ} (hj : j < D.d) :
    2*(D.R j).coeff (2*D.r) = 2*D.P 0 (2*D.r)+(j:ℤ)*(j+1)-
      if 2*D.r ∈ D.U then 2*(j:ℤ) else 0 := by
  induction j with
  | zero => simp [R,D.p_at hj]
  | succ j ih =>
    have he := ih (by omega)
    rw [← D.R_step hj,D.U_two _ (D.R_low hj),D.R_gap hj,D.R_zero _ hj] at he
    push_cast at *
    split_ifs at * <;> linarith

theorem p_two : 0 ≤ D.P 0 (2*D.r) := by
  have := D.before
  have := D.r_pos
  refine D.p_start (by omega) (by omega) fun u hu hn hl ↦ ?_
  rw [D.inner_two hu hn hl,show 2*D.r-D.r=D.r by omega]
  exact D.r_mem

end Table
end LightLabel
