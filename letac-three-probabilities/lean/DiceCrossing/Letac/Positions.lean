module

public import DiceCrossing.Letac.Boundary
public import DiceCrossing.Letac.Splits

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {x y : ℤ}

def width (S : Finset ℤ) (hn : S.Nonempty) := S.max' hn - S.min' hn

theorem uniform.width_difference (h : uniform A B) (ha : A.light.Nonempty) (hb : B.light.Nonempty) :
    width A.light ha - width B.light hb = width A.labels A.nonempty - width B.labels B.nonempty := by
  have hl := (h.edge ha hb true).1
  have hr := (h.edge ha hb false).1
  simp only [extreme,ite_true,Bool.false_eq_true,ite_false] at hl hr
  unfold width
  omega

theorem uniform.different_widths (h : uniform A B) (ha : A.light.Nonempty) :
    width A.labels A.nonempty ≠ width B.labels B.nonempty := by
  intro he
  unfold width at he
  have hl := h.maximal (least A B)
  have hr := h.maximal (greatest A B)
  have hu := h.unique (mem_pairs.mpr ⟨max'_mem _ A.nonempty,min'_mem _ B.nonempty,rfl⟩)
    hr.1 hl.2
  have hp : (A.labels.min' A.nonempty,B.labels.max' B.nonempty) ∈
      pairs A B (A.labels.max' A.nonempty+B.labels.min' B.nonempty) :=
    mem_pairs.mpr ⟨min'_mem ..,max'_mem ..,by omega⟩
  rw [hu,mem_singleton,Prod.mk.injEq] at hp
  obtain ⟨x,hx⟩ := ha
  have h₁ := A.labels.min'_le _ (mem_filter.mp hx).1
  have h₂ := A.labels.le_max' _ (mem_filter.mp hx).1
  have : x = A.labels.min' A.nonempty := by omega
  exact hl.1 (this ▸ hx)

theorem uniform.different_light_widths (h : uniform A B) (ha : A.light.Nonempty)
    (hb : B.light.Nonempty) : width A.light ha ≠ width B.light hb := by
  have := h.width_difference ha hb
  have := h.different_widths ha
  omega

/-- After translation to either end, a maximal label cannot coincide with a
lighter label of the other die. -/
theorem uniform.forbidden (h : uniform A B) (hx : x ∈ A.labels) (hm : x ∉ A.light)
    (hy : y ∈ B.light) (d : Bool) :
    x - extreme d A.labels A.nonempty ≠ y - extreme d B.labels B.nonempty := by
  intro he
  have hm' := h.maximal (extreme_pairs d A B)
  have hu := h.unique (mem_pairs.mpr ⟨hx,extreme_mem d _ B.nonempty,rfl⟩) hm hm'.2
  have hp : (extreme d A.labels A.nonempty,y) ∈ pairs A B (x + extreme d B.labels B.nonempty) :=
    mem_pairs.mpr ⟨extreme_mem ..,(mem_filter.mp hy).1,by omega⟩
  rw [hu,mem_singleton,Prod.mk.injEq] at hp
  exact hm'.2 (hp.2 ▸ hy)

theorem zero_width {S : Finset ℤ} (h : S.card = 1) (hs : S.Nonempty) : width S hs = 0 := by
  unfold width
  exact sub_eq_zero.mpr (card_le_one_iff.mp h.le (max'_mem ..) (min'_mem ..))

theorem no_singletons : excludes 1 1 := by
  intro A B h ha hb
  have hA := card_pos.mp (show 0 < A.light.card by omega)
  have hB := card_pos.mp (show 0 < B.light.card by omega)
  exact h.different_light_widths hA hB ((zero_width ha hA).trans (zero_width hb hB).symm)

end Letac
