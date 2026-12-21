module

public import DiceCrossing.Letac.Common

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die}

/-- Removing one maximal probability leaves at most one smaller value. -/
theorem uniform.single_value (h : uniform A B) (ha : (A.labels.image A.p).card ≤ 2) :
    ∃ a, ∀ i ∈ A.light, A.p i = a := by
  let m := A.labels.min' A.nonempty
  have hm : m ∈ A.labels := min'_mem ..
  have hn : m ∉ A.light := (h.maximal (least A B)).1
  let S := (A.labels.image A.p).erase (A.p m)
  have hs : S.card ≤ 1 := by
    unfold S
    rw [card_erase_of_mem (mem_image_of_mem A.p hm)]
    omega
  have mem (i) (hi : i ∈ A.light) : A.p i ∈ S := by
    obtain ⟨hi',j,hj,he⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨(he.trans_le (Die.le_maximal hm hn hj)).ne,mem_image_of_mem _ hi'⟩
  by_cases alone : A.light.Nonempty
  · obtain ⟨i,hi⟩ := alone
    exact ⟨A.p i, fun j hj ↦ card_le_one.mp hs _ (mem j hj) _ (mem i hi)⟩
  · exact ⟨0,fun i hi ↦ (alone ⟨i,hi⟩).elim⟩

/-- Uniform attainable sums and at most two probabilities per die force fairness. -/
theorem uniform.two_values (h : uniform A B) (ha : (A.labels.image A.p).card ≤ 2)
    (hb : (B.labels.image B.p).card ≤ 2) : A.fair ∧ B.fair := by
  obtain ⟨a,ha'⟩ := h.single_value ha
  obtain ⟨b,hb'⟩ := h.swap.single_value hb
  exact Counts.common h ha' hb'

end Letac
