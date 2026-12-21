module

public import LightLabel.PartnerWidth

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

def band (a n : ℕ) (v : ℤ) :=
  (Ico a n).image fun j : ℕ ↦ (j:ℤ)*D.t+v

theorem band_card (a n : ℕ) (v : ℤ) : (D.band a n v).card = n-a := by
  unfold band
  rw [card_image_of_injective,Nat.card_Ico]
  intro j k h
  exact_mod_cast mul_right_cancel₀ D.tpos.ne' (add_right_cancel h)

theorem band_free {v w : ℤ} (hv : v < w) (hw : w-v < 2*D.t)
    (hg : w-v ≠ D.t) (a n b m : ℕ) : Disjoint (D.band a n v) (D.band b m w) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  obtain ⟨k,_,he⟩ := mem_image.mp hy
  exact D.different_rows hv hw hg j k he.symm

def positions := (D.band 1 D.d 0 ∪ D.band 1 D.d D.r) ∪ D.band 2 (D.d-1) (2*D.r)

theorem positions_count : D.positions.card = 3*D.d-5 := by
  have hp := D.r_pos
  have ht := D.before
  have hn := D.not_twice
  have hd := D.deg_five
  rw [positions,card_union_of_disjoint,card_union_of_disjoint,
    D.band_card,D.band_card,D.band_card]
  · omega
  · exact D.band_free (by omega) (by omega) (by omega) _ _ _ _
  · rw [disjoint_union_left]
    exact ⟨D.band_free (by omega) (by omega) (by omega) _ _ _ _,
      D.band_free (by omega) (by omega) (by omega) _ _ _ _⟩

theorem pos_mem {i : ℤ} (hi : i ∈ D.positions) : i ∈ D.lights ∧ i ≤ D.limit := by
  have hp := D.r_pos
  have ht := D.before
  have hd := D.deg_five
  have hb (j : ℕ) (hj : j < D.d) : (j:ℤ)*D.t ≤ ((D.d:ℤ)-1)*D.t :=
    mul_le_mul_of_nonneg_right (by omega) D.tpos.le
  unfold limit
  rcases mem_union.mp hi with h|h
  · obtain h|h := mem_union.mp h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
      rw [add_zero]
      exact ⟨D.light_at h₁ h₂ (by rw [D.multAt _ h₂];omega),by have := hb j h₂;omega⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
      refine ⟨D.light_at h₁ h₂ ?_,by have := hb j h₂;omega⟩
      rw [D.at_offset h₂,D.R_gap h₂]
      omega
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
    have hj : j < D.d := by omega
    refine ⟨D.light_at (j:=j) (by omega) hj ?_,?_⟩
    · rw [D.at_offset hj]
      exact ((D.r_positive hj (by omega)).resolve_right (by omega)).ne'
    have := hb (j+1) (by omega)
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at this
    omega

end Table
end LightLabel
