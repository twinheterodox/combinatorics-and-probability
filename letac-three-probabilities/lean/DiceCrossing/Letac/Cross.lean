module

public import DiceCrossing.Letac.Four

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {u v : ℤ}

theorem uniform.cross (h : uniform A B) (ha : A.light.Nonempty) (hb : B.light.Nonempty)
    (hm : (u,v) ∈ pairs A B (A.light.min' ha + B.light.max' hb))
    (hn : (u,v) ≠ (A.light.min' ha,B.light.max' hb)) :
    u ∈ inside A ha ∨ v ∈ inside B hb := by
  obtain ⟨hu,hv,he⟩ := mem_pairs.mp hm
  have h₁ : u ≠ A.light.min' ha := fun e ↦ hn (Prod.ext e (by dsimp; omega))
  have h₂ : v ≠ B.light.max' hb := fun e ↦ hn (Prod.ext (by dsimp; omega) e)
  have h₃ : u ∈ A.light ∨ v ∈ B.light := by
    have hne : (mixed A B (A.light.min' ha + B.light.max' hb)).Nonempty :=
      ⟨(A.light.min' ha,B.light.max' hb),mem_filter.mpr
        ⟨mem_pairs.mpr ⟨(mem_filter.mp (min'_mem _ ha)).1,
          (mem_filter.mp (max'_mem _ hb)).1,rfl⟩,Or.inl (min'_mem _ ha)⟩⟩
    exact (mem_filter.mp (show (u,v) ∈ mixed A B (A.light.min' ha + B.light.max' hb)
      by rwa [h.all_mixed hne])).2
  by_contra! hnot
  have hA (e : u ∈ A.light) : u = A.light.max' ha := by
    by_contra hn'
    exact hnot.1 (mem_erase.mpr ⟨hn',mem_erase.mpr ⟨h₁,e⟩⟩)
  have hB (e : v ∈ B.light) : v = B.light.min' hb := by
    by_contra hn'
    exact hnot.2 (mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨hn',e⟩⟩)
  by_cases e : u ∈ A.light
  · have := hA e
    by_cases e' : v ∈ B.light
    · have := hB e'
      apply h.different_light_widths ha hb
      unfold width
      omega
    · have hf := (h.edge ha hb false).1
      apply h.swap.forbidden hv e' (min'_mem _ ha) false
      simp only [extreme,Bool.false_eq_true,ite_false] at hf ⊢
      omega
  · have := hB (h₃.resolve_left e)
    have hf := (h.edge ha hb true).1
    apply h.forbidden hu e (max'_mem _ hb) true
    simp only [extreme,ite_true] at hf ⊢
    omega

theorem no_two_two : excludes 2 2 := by
  intro A B h ha hb
  have hA := card_pos.mp (show 0 < A.light.card by omega)
  have hB := card_pos.mp (show 0 < B.light.card by omega)
  have := inside_size hA (by omega)
  have := inside_size hB (by omega)
  obtain ⟨u,v,hm,hn⟩ := h.competitor (min'_mem _ hA) (mem_filter.mp (max'_mem _ hB)).1
  rcases h.cross hA hB hm hn with hu|hv
  · have := card_pos.mpr (show (inside A hA).Nonempty from ⟨u,hu⟩)
    omega
  · have := card_pos.mpr (show (inside B hB).Nonempty from ⟨v,hv⟩)
    omega

end Letac
