module

public import LightLabel.LargeSpan

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem outside (hs : D.t < D.r) {h : ℕ} (hb : D.Break h) : False := by
  have hh := D.more_than_three hs hb
  have hr := D.r_pos
  let S := (D.falls h).erase 0
  let a := ((h:ℤ)-2)*D.r
  have ha : 2*D.r ≤ a := by
    unfold a
    linarith [mul_le_mul_of_nonneg_right hh hr.le]
  have hsmall : ((S.filter fun u ↦ u < a).card:ℤ) < h-3 := by
    have hw := D.pack (S.filter fun u ↦ u < a)
      (Subset.trans (filter_subset ..) (Subset.trans (erase_subset ..) (filter_subset ..)))
      (lo:=2*D.r) (hi:=a-1) (by omega) (by
        intro u hu
        obtain ⟨hu,hlt⟩ := mem_filter.mp hu
        obtain ⟨hn,hu⟩ := mem_erase.mp hu
        exact ⟨D.next_two (mem_filter.mp hu).1 hn
          (fun he ↦ (D.at_gap hs hb).1 (he ▸ hu)),by omega⟩)
    by_contra! hle
    unfold a at hw
    linarith [mul_le_mul_of_nonneg_right hle hr.le]
  have hlarge : (S.filter fun u ↦ ¬ u < a).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u hu v hv
    obtain ⟨hu,hlu⟩ := mem_filter.mp hu
    obtain ⟨hv,hlv⟩ := mem_filter.mp hv
    obtain ⟨hn,hu⟩ := mem_erase.mp hu
    obtain ⟨hn',hv⟩ := mem_erase.mp hv
    exact D.lone_heavy (mem_filter.mp hu).1 (mem_filter.mp hv).1
      (D.large_fall hs hb hu hn (le_of_not_gt hlu))
      (D.large_fall hs hb hv hn' (le_of_not_gt hlv))
  have hsize : (D.falls h).card ≤ S.card+1 := by
    by_cases hz : 0 ∈ D.falls h
    · unfold S;rw [card_erase_of_mem hz];omega
    · unfold S;rw [erase_eq_of_notMem hz];omega
  have := card_filter_add_card_filter_not (s:=S) (p:=fun u ↦ u < a)
  have := D.many_falls hs hb
  omega

theorem before : D.r < D.t := by
  have hn : D.t ≠ D.r := fun he ↦ D.light.2.2 (he.symm ▸ D.r_mem)
  by_contra! h
  have hs : D.t < D.r := lt_of_le_of_ne h hn
  obtain ⟨_,hb⟩ := D.departure (D.empty_gap hs).1
  exact D.outside hs hb

theorem after : D.r < D.s := by
  rw [← D.flip_gap]
  exact D.flip.before

theorem others :
    ∃ u ∈ D.U, ∃ v ∈ D.U, 0 < u ∧ u < D.t ∧ D.t < v ∧ v < D.m := by
  have := D.r_pos
  have := D.before
  have := D.after
  have := D.split
  exact ⟨_,D.r_mem,_,D.symmetry _ D.r_mem,by omega⟩

end Table
end LightLabel
