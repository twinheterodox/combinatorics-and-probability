module

public import LightLabel.Progression

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem adjacent_first : nextUnit (D.dice D.symmetry) 0 D.r :=
  ⟨D.zero,D.r_mem,D.r_pos,fun _ hu h ↦ D.r_le hu h.ne'⟩

theorem adjacent_last : nextUnit (D.dice D.symmetry) (D.m-D.r) D.m := by
  have hp := D.r_pos
  refine ⟨D.symmetry _ D.r_mem,D.last,by omega,?_⟩
  intro u hu h
  by_contra! he
  have := D.r_le (D.symmetry u hu) (by omega)
  omega

theorem apart {u v : ℤ} (hu : u ∈ D.U) (hv : v ∈ D.U) (he : u < v) :
    D.r ≤ v-u := by
  let S := D.U.filter (u < ·)
  have hs : S.Nonempty := ⟨v,mem_filter.mpr ⟨hv,he⟩⟩
  let w := S.min' hs
  have hw := mem_filter.mp (min'_mem _ hs)
  have hn : nextUnit (D.dice D.symmetry) u w :=
    ⟨hu,hw.1,hw.2,fun x hx h ↦ min'_le _ x (mem_filter.mpr ⟨hx,h⟩)⟩
  have hle : w ≤ v := min'_le _ _ (mem_filter.mpr ⟨hv,he⟩)
  exact (gap_bounds _ _ _ _ _ D.adjacent_first D.adjacent_last hn).2.1.trans
    (sub_le_sub_right hle _)

theorem three_r : 3*D.r < D.m := by
  have hr := D.r_pos
  have hm := D.upper _ D.r_mem
  by_contra! h
  apply D.irregular
  intro u hu hl
  have h₀ := D.first _ hu
  have h₁ := D.apart hu D.last hl
  by_cases hz : u = 0
  · simpa [hz] using D.r_mem
  have h₂ := D.r_le hu hz
  by_cases he : u = D.r
  · have hs := D.symmetry _ D.r_mem
    rcases lt_trichotomy D.r (D.m-D.r) with ha|ha|ha
    · have := D.apart D.r_mem hs ha
      rwa [show u+D.r=D.m-D.r by omega]
    · rw [show u+D.r=D.m by omega]; exact D.last
    · omega
  have h₃ := D.apart D.r_mem hu (by omega)
  rw [show u+D.r=D.m by omega]
  exact D.last

theorem next_two {u : ℤ} (hu : u ∈ D.U) (h : u ≠ 0) (h' : u ≠ D.r) :
    2*D.r ≤ u := by
  have := D.r_le hu h
  have := D.apart D.r_mem hu (by omega)
  omega

theorem first_light : D.b (D.t+D.r) = D.a := by
  have := (chain (D.dice D.symmetry) _ _ D.zero D.r_mem D.r_pos).1 D.adjacent_first
  simpa [dice] using this

end Table
end LightLabel
