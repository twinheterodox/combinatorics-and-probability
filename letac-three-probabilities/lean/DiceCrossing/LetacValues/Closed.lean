module

public import DiceCrossing.LetacValues.Fill

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {a b : ℝ} {A B : Die} {x : ℤ}

theorem uniform.closed_two (h : uniform A B) (hx : A.light = {x})
    (ha : 0 < A.weight x ∧ A.weight x < 1) (hb : 0 < b ∧ b < 1) (hi : IsIntegral ℤ b)
    (hab : A.weight x+b=1) (hne : A.weight x ≠ b)
    (all : ∀ i ∈ B.light, B.weight i = A.weight x ∨ B.weight i = b) :
    Steps.closed (steps A x) (B.light.filter fun y ↦ B.weight y = b) := by
  intro z d e hd he hde hd' he'
  obtain ⟨hy,hyb⟩ := mem_filter.mp hd'
  obtain ⟨hw,hwb⟩ := mem_filter.mp he'
  let S := incoming A B x z
  have hym : z-d ∈ S := mem_incoming.mpr ⟨hy,by rwa [show z-(z-d)=d by omega]⟩
  have hwm : z-e ∈ S := mem_incoming.mpr ⟨hw,by rwa [show z-(z-e)=e by omega]⟩
  have hyw : z-d ≠ z-e := by omega
  have pos (i) (hi : i ∈ S) : 0 ≤ B.weight i :=
    (h.swap.fraction (mem_incoming.mp hi).1).1.le
  have lower : b+b ≤ ∑ i ∈ S, B.weight i := by
    have hs := sum_le_sum_of_subset_of_nonneg
      (insert_subset hym (singleton_subset_iff.mpr hwm)) (fun j hj _ ↦ pos j hj)
    rwa [Finset.sum_pair hyw,hyb,hwb] at hs
  have row := h.row_zero_or_one (x+z)
  rw [h.incoming_total hx] at row
  by_cases hz : z ∈ B.labels
  · by_cases hl : z ∈ B.light
    · rw [Die.coeff_light hl] at row
      rcases all z hl with hh|hh
      · rw [hh] at row
        rcases row with row|row <;> nlinarith [sq_pos_of_pos hb.1]
      · exact mem_filter.mpr ⟨hl,hh⟩
    · rw [Die.coeff,ite_eq_left hz,h.swap.unit hz hl] at row
      rcases row with row|row <;> linarith [hb.1]
  rw [Die.coeff,ite_eq_right hz,mul_zero,zero_add] at row
  have total : ∑ i ∈ S, B.weight i = 1 := row.resolve_left (by linarith [hb.1])
  have pure (i) (hi : i ∈ S) : B.weight i=b := by
    rcases all i (mem_incoming.mp hi).1 with eq|eq
    · have hid : i ≠ z-d := fun h ↦ hne (eq.symm.trans (h.symm ▸ hyb))
      have hie : i ≠ z-e := fun h ↦ hne (eq.symm.trans (h.symm ▸ hwb))
      have hs := sum_le_sum_of_subset_of_nonneg
        (insert_subset hi (insert_subset hym (singleton_subset_iff.mpr hwm)))
        (fun j hj _ ↦ pos j hj)
      rw [sum_insert (by simp [hid,hie]),Finset.sum_pair hyw,eq,hyb,hwb] at hs
      linarith [hb.1]
    · exact eq
  rw [sum_congr rfl pure,sum_const,nsmul_eq_mul] at total
  exact (no_ratio hb hi S.card 1 (by decide) (by simpa using total)).elim

end Letac
