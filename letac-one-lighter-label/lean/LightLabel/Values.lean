module

public import LightLabel.Bonus

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem count_more (ht : 2*D.r < D.t ∨ 2*D.r ∉ D.U) :
    2*(D.d-1)+1 ≤ D.vals.card := by
  have := D.deg_five
  obtain ⟨i,hi,hn,_⟩ := D.bonus ht
  have he := card_le_card (insert_subset hi (D.pair_subset (n:=D.d-1) (by omega)))
  rwa [card_insert_of_notMem hn,D.pair_count (by omega)] at he

theorem count_wide (ht : 2*D.r < D.t) : 11 ≤ D.vals.card := by
  have hd := D.deg_five
  have he : D.d-1 < D.d := by omega
  obtain ⟨i,hi,hn,h₃,h₄⟩ := D.bonus (.inl ht)
  have hy := D.level_two ht (show 3≤3 by decide) (by omega)
  have hz := D.level_two ht (show 3≤4 by decide) (by omega)
  have hle := card_le_card (insert_subset hy.mem (insert_subset hz.mem
    (insert_subset hi (D.pair_subset he))))
  rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem hn,D.pair_count he] at hle
  · omega
  · rw [mem_insert]
    rintro (h|h)
    · have hx := D.same_coord h hz.deg
      rw [hz.eq,h₄] at hx
      have := D.r_large hz.deg (by omega)
      omega
    · exact D.extra_two ht (by omega) hz.deg he h
  · rw [mem_insert,mem_insert]
    rintro (h|h|h)
    · have := (hy.compare hz h).1
      omega
    · have hx := D.same_coord h hy.deg
      rw [hy.eq] at hx
      have := D.r_large hy.deg (by omega)
      omega
    · exact D.extra_two ht (by omega) hy.deg he h

theorem value_count (ht : D.s < D.t) : 11 ≤ D.vals.card := by
  by_cases hw : 2*D.r < D.t
  · exact D.count_wide hw
  have he := D.not_twice
  have hm := D.split
  have hq := D.short_four (by omega)
  have hle := D.count_more (.inr (D.wide_of_four hq))
  have hd := D.deg_five
  by_contra! hn
  have ht' : D.flip.t < D.flip.s := by
    change D.s < D.m-D.s
    omega
  have hq' : D.flip.U.card = 4 := by rwa [D.flip_units]
  have h := D.flip.quintic ht' (show D.d=5 by omega) hq'
  have h' : D.a < 1/2 := D.half (by omega)
  exact h'.not_gt h.1

theorem values : 11 ≤ D.vals.card := by
  rcases lt_or_gt_of_ne D.offCenter with ht|ht
  · have ht' : D.flip.s < D.flip.t := by
      change D.m-(D.m-D.t)<D.m-D.t
      omega
    have hs : D.flip.vals ⊆ D.vals := by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact mem_image_of_mem _ ((D.mem_lights (i:=D.n-i)).mpr (D.flip.mem_lights.mp hi))
    exact (D.flip.value_count ht').trans (card_le_card hs)
  · exact D.value_count ht

end Table
end LightLabel
