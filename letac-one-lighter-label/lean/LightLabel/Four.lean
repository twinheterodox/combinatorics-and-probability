module

public import LightLabel.Endpoints

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

def quartet : Finset ℤ := {0,D.r,D.m-D.r,D.m}

theorem quartet_subset : D.quartet ⊆ D.U := by
  intro u hu
  simp only [quartet,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact D.zero
  · exact D.r_mem
  · exact D.symmetry _ D.r_mem
  · exact D.last

theorem quartet_card : D.quartet.card = 4 := by
  have := D.three_r
  have := D.r_pos
  unfold quartet
  rw [card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),
    card_insert_of_notMem (by simp;omega),card_singleton]

theorem size : 4 ≤ D.U.card := D.quartet_card ▸ card_le_card D.quartet_subset

theorem of_four (hq : D.U.card = 4) : D.U = D.quartet :=
  (eq_of_subset_of_card_le D.quartet_subset (by rw [hq,D.quartet_card])).symm

theorem short_four (hm : D.m < 4*D.r) : D.U.card = 4 := by
  have hp := D.r_pos
  have hh := D.size
  by_contra! hn
  linarith [D.span,mul_le_mul_of_nonneg_right (show (5:ℤ) ≤ D.U.card by omega) hp.le]

theorem not_twice : D.t ≠ 2*D.r := by
  intro he
  have h₁ := D.three_r
  have h₂ := D.r_pos
  have hx := D.flip.diff (x:=D.r) (y:=D.m-D.r)
    (by rw [D.flip_units];exact D.r_mem) (by rw [D.flip_units];exact D.symmetry _ D.r_mem)
    (by omega)
  rw [show D.m-D.r-D.r=D.flip.t by change _=D.m-D.t;omega,D.flip.middle] at hx
  exact (sub_pos.mpr D.flip.wt.2).ne' hx

theorem wide_of_four (hq : D.U.card = 4) : 2*D.r ∉ D.U := by
  have := D.three_r
  have := D.r_pos
  rw [D.of_four hq]
  simp only [quartet,mem_insert,mem_singleton]
  omega

theorem deg_five : 5 ≤ D.d := by
  rcases lt_or_gt_of_ne D.offCenter with ht|ht
  · exact D.five_le ht
  · exact D.flip.five_le (by change D.m-D.t < D.m-(D.m-D.t);omega)

theorem coeffs : D.e 1 = 1 ∧ D.e 2 = 1 ∧ D.e 3 = 1 := by
  rcases lt_or_gt_of_ne D.offCenter with ht|ht
  · exact ⟨D.trace ht,(D.second ht).1,D.third ht⟩
  · have h : D.flip.t < D.flip.s := by change D.m-D.t < D.m-(D.m-D.t);omega
    exact ⟨D.flip.trace h,(D.flip.second h).1,D.flip.third h⟩

end Table
end LightLabel
