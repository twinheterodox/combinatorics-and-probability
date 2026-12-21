module

public import LightLabel.Bands

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem from_right {i : ℤ} (hi : i ∈ D.flip.lights) : D.n-i ∈ D.lights :=
  D.mem_lights.mpr (D.flip.mem_lights.mp hi)

theorem position_count : 6*D.d-11 ≤ D.lights.card := by
  let S := D.flip.positions.erase D.flip.limit
  let g : ℤ → ℤ := fun i ↦ D.n-i
  have hc : D.positions ∪ S.image g ⊆ D.lights := by
    rw [union_subset_iff]
    refine ⟨fun _ hi ↦ (D.pos_mem hi).1,?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact D.from_right (D.flip.pos_mem (mem_erase.mp hj).2).1
  have he : Disjoint D.positions (S.image g) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
    have hm := (D.pos_mem hi).2
    change D.n-j ≤ D.limit at hm
    obtain ⟨hn,h⟩ := mem_erase.mp hj
    have := (D.flip.pos_mem h).2
    have := D.limit_span
    omega
  have hg : Function.Injective g := by intro i j h;unfold g at h;omega
  have h := card_le_card hc
  rw [card_union_of_disjoint he,card_image_of_injective S hg,D.positions_count] at h
  have hl : D.flip.positions.card ≤ S.card+1 := by
    by_cases hz : D.flip.limit ∈ D.flip.positions
    · unfold S;rw [card_erase_of_mem hz];omega
    · unfold S;rw [erase_eq_of_notMem hz];omega
  rw [D.flip.positions_count] at hl
  change 3*D.d-5 ≤ S.card+1 at hl
  omega

theorem high (hd : 52 ≤ D.d) : 301 ≤ D.lights.card := by
  have := D.position_count
  omega

theorem total_count (hl : 301 ≤ D.lights.card) : 303 ≤ D.S.card := by
  have hlen := D.length_bound
  have hd := D.deg_five
  have hm := D.three_r
  have hp := D.r_pos
  have hn : 0 < D.n := by
    have := mul_nonneg (show (0:ℤ) ≤ D.d-1 by omega) (show 0 ≤ D.m by omega)
    omega
  have hh : insert 0 (insert D.n D.lights) ⊆ D.S :=
    insert_subset ((D.support 0).mpr (by rw [D.start];norm_num))
      (insert_subset ((D.support _).mpr (by rw [D.stop];norm_num)) (filter_subset ..))
  have h := card_le_card hh
  rw [card_insert_of_notMem,card_insert_of_notMem] at h
  · omega
  · simp [D.mem_lights,D.stop]
  · simp [D.mem_lights,D.start,hn.ne]

end Table
end LightLabel
