module

public import LightLabel.TwiceGap

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem U_three (h₂ : 2*D.r ∈ D.U) (f : Poly) (hf : Low f) :
    (D.Ux*f).coeff (3*D.r) = f.coeff (3*D.r)+f.coeff (2*D.r)+f.coeff D.r+
      if 3*D.r ∈ D.U then f.coeff 0 else 0 := by
  have hp := D.r_pos
  let S := ((D.U.erase 0).erase D.r).erase (2*D.r)
  have he : (∑ u ∈ S, f.coeff (3*D.r-u)) =
      ∑ u ∈ S, if u = 3*D.r then f.coeff 0 else 0 := by
    refine sum_congr rfl fun u hu ↦ ?_
    obtain ⟨hn,hm⟩ := mem_erase.mp hu
    obtain ⟨hn',hm⟩ := mem_erase.mp hm
    obtain ⟨hn'',hm⟩ := mem_erase.mp hm
    have := D.apart h₂ hm (lt_of_le_of_ne (D.next_two hm hn'' hn') hn.symm)
    split
    · rename_i h;rw [h,sub_self]
    · exact hf _ (by omega)
  have hx : 2*D.r ∈ (D.U.erase 0).erase D.r :=
    mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,h₂⟩⟩
  rw [Ux,pattern_mul,← add_sum_erase _ _ D.zero,sub_zero,← add_sum_erase _ _
    (mem_erase.mpr ⟨hp.ne',D.r_mem⟩),← add_sum_erase _ _ hx,← add_assoc,← add_assoc,
    show 3*D.r-D.r=2*D.r by omega,show 3*D.r-2*D.r=D.r by omega,he,sum_ite_eq']
  simp [S,show 3*D.r ≠ 0 by omega,show 3*D.r ≠ D.r by omega,show 3*D.r ≠ 2*D.r by omega]

theorem R_three (ht : 2*D.r < D.t) (h₂ : 2*D.r ∈ D.U) :
    (3*D.r ∉ D.U → 2 ≤ (D.R 2).coeff (3*D.r)) ∧
    (3*D.r ∈ D.U → (D.R 3).coeff (3*D.r) = -1) := by
  have hd := D.deg_five
  have hp := D.r_pos
  have hz := D.unit_zero h₂ (by omega)
  have hx : 0 ≤ D.P 0 (3*D.r) := by
    refine D.p_start (by omega) (by omega) fun u hu hn hl ↦ ?_
    rcases D.inner_three h₂ hu hn hl with he|he
    · rwa [show 3*D.r-u=2*D.r by omega]
    · rw [show 3*D.r-u=D.r by omega];exact D.r_mem
  have he (j : ℕ) (hj : j+1 < D.d) := D.R_step hj
  have ha (j : ℕ) (hj : j+1 < D.d) :
      (D.R j).coeff (3*D.r) = (D.R (j+1)).coeff (3*D.r)+(D.R (j+1)).coeff (2*D.r)
        -↑(j+1)+(if 3*D.r ∈ D.U then 1 else 0) := by
    rw [← he j hj,D.U_three h₂ _ (D.R_low hj),D.R_gap hj,D.R_zero _ hj,sub_eq_add_neg]
  have h₁ := ha 0 (by omega)
  have h₃ := ha 1 (by omega)
  have h₄ := ha 2 (by omega)
  have h₅ := D.R_two (j:=1) (by omega)
  have h₆ := D.R_two (j:=2) (by omega)
  have h₇ := D.R_two (j:=3) (by omega)
  rw [show D.R 0 = D.p 0 by rw [R,pow_zero,one_mul],D.p_at (by omega)] at h₁
  norm_num [h₂,hz] at h₁ h₃ h₄ h₅ h₆ h₇
  constructor
  · intro hm
    simp only [ite_eq_right hm] at h₁ h₃
    omega
  · intro hm
    have := D.unit_zero hm (by omega)
    simp only [ite_eq_left hm] at h₁ h₃ h₄
    omega

end Table
end LightLabel
