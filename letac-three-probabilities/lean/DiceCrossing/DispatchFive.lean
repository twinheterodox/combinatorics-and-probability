module

public import DiceCrossing.Twelve

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

namespace Five
variable {a b u v t l r : ℝ}

theorem dispatch (h : Row a b u v t l r) (ht : options b v t)
    (hl : options a u l) (hr : options b v r) (e : t=v ∨ r=v) : False := by
  rcases e with rfl|rfl
  · rcases hl with rfl|rfl|rfl <;> rcases hr with rfl|rfl|rfl
    · exact h.diagonal (.inl ⟨rfl,rfl⟩)
    · exact branch0 h
    · exact branch1 h
    · exact branch2 h
    · exact h.diagonal (.inr (.inl ⟨rfl,rfl⟩))
    · exact branch3 h
    · exact branch4 h
    · exact branch5 h
    exact h.diagonal (.inr (.inr ⟨rfl,rfl⟩))
  rcases ht with rfl|rfl|ht
  · rcases hl with rfl|rfl|rfl
    · exact branch6 h
    · exact branch7 h
    exact branch8 h
  · rcases hl with rfl|rfl|rfl
    · exact branch9 h
    · exact branch10 h
    exact branch11 h
  subst t
  rcases hl with rfl|rfl|rfl
  · exact branch1 h
  · exact branch3 h
  exact h.diagonal (.inr (.inr ⟨rfl,rfl⟩))
end Five
end DiceCrossing
