module

public import DiceCrossing.Letac.Single

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {x y : ℤ}

/-- The subsets in the one-light-label equations are the images of
the other representations under second projection. -/
theorem uniform.subset_equation (h : uniform A B) (ha : A.light = {x})
    (hb : B.light.Nonempty) (hy : y ∈ B.light) :
    ∃ S : Finset ℤ, S.Nonempty ∧ S ⊆ inside B hb ∧ y ∉ S ∧
      A.weight x * B.weight y + ∑ j ∈ S, B.weight j = 1 := by
  have hx : x ∈ A.light := by simp [ha]
  have he : (x,y) ∈ pairs A B (x+y) :=
    mem_pairs.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1,rfl⟩
  let R := (pairs A B (x+y)).erase (x,y)
  have info : ∀ p ∈ R, p.1 ∉ A.light ∧ p.2 ∈ inside B hb ∧ p.2 ≠ y := by
    rintro ⟨i,j⟩ hp
    exact h.other ha hb hy (mem_erase.mp hp).2 (mem_erase.mp hp).1
  refine ⟨R.image Prod.snd,?_,?_,?_,?_⟩
  · obtain ⟨u,v,hm,hn⟩ := h.competitor hx (mem_filter.mp hy).1
    exact ⟨v,mem_image.mpr ⟨(u,v),mem_erase.mpr ⟨hn,hm⟩,rfl⟩⟩
  · intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact (info p hp).2.1
  · intro he'
    obtain ⟨p,hp,hpy⟩ := mem_image.mp he'
    exact (info p hp).2.2 hpy
  · have hinj : Set.InjOn Prod.snd (R : Set (ℤ × ℤ)) := by
      rintro ⟨u,v⟩ huv ⟨i,j⟩ hij e
      have := (mem_pairs.mp (mem_erase.mp huv).2).2.2
      have := (mem_pairs.mp (mem_erase.mp hij).2).2.2
      change v = j at e
      rw [Prod.mk.injEq]
      omega
    have hsum := h.normalized (show (pairs A B (x+y)).Nonempty from ⟨_,he⟩)
    rw [← sum_erase_add _ _ he] at hsum
    rw [sum_image hinj,add_comm]
    refine Eq.trans ?_ hsum
    apply congrArg (· + A.weight x * B.weight y)
    apply sum_congr rfl
    rintro ⟨u,v⟩ hp
    dsimp
    rw [h.unit (mem_pairs.mp (mem_erase.mp hp).2).1 (info _ hp).1,one_mul]

theorem uniform.lower_equation (h : uniform A B) (ha : A.light = {x})
    (hb : B.light.Nonempty) :
    ∃ S : Finset ℤ, S.Nonempty ∧ S ⊆ inside B hb ∧
      ∑ j ∈ S, B.weight j = 1 - A.weight x + A.weight x ^ 2 := by
  have hA : A.light.Nonempty := ha.symm ▸ singleton_nonempty _
  have he : extreme true A.light hA = x := mem_singleton.mp (ha ▸ extreme_mem ..)
  have hc := h.complement hA hb true
  rw [he] at hc
  change A.weight x + B.weight (B.light.min' hb) = 1 at hc
  obtain ⟨S,hS,hs,_,he'⟩ := h.subset_equation ha hb (min'_mem _ hb)
  exact ⟨S,hS,hs,by linarith [congrArg (A.weight x * ·) hc]⟩

end Letac
