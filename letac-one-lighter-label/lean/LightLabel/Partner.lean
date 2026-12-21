module

public import LightLabel.Structure

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

open Letac

theorem partner (A B : Die) (x : ℤ) (hx : A.light = {x}) (hu : uniform A B) :
    303 ≤ B.labels.card ∧ 301 ≤ B.light.card ∧ 11 ≤ (B.light.image B.p).card := by
  let D := normalize hu hx
  have hm (i : ℤ) (hi : i ∈ D.lights) :
      low B+i ∈ B.light ∧ D.b i = B.p (low B+i) / B.p (low B) := by
    have he : i ∈ shift B B.labels := (mem_filter.mp hi).1
    obtain ⟨v,hv,hv'⟩ := mem_image.mp he
    have hl : low B+i ∈ B.labels := by rwa [show low B+i=v by omega]
    have hw : D.b i = B.weight (low B+i) := by
      change B.coeff (low B+i) = _
      rw [Die.coeff,ite_eq_left hl]
    refine ⟨?_,hw⟩
    by_contra hn
    have hh := (D.mem_lights.mp hi).2
    rw [hw,hu.swap.unit hl hn] at hh
    exact lt_irrefl _ hh
  refine ⟨D.support_count.trans (show (shift B B.labels).card ≤ B.labels.card from card_image_le),
    D.light_count.trans ?_,D.values.trans ?_⟩
  · refine card_le_card_of_injOn (fun i => low B+i) (fun i hi => (hm i hi).1) ?_
    intro a _ b _ he
    exact add_left_cancel he
  · have hs : D.vals ⊆ (B.light.image B.p).image (fun p => p/B.p (low B)) := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨_,mem_image_of_mem B.p (hm _ hi).1,(hm _ hi).2.symm⟩
    exact (card_le_card hs).trans card_image_le
end LightLabel
