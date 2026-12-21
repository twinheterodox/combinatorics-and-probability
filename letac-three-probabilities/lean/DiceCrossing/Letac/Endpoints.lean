module

public import DiceCrossing.Letac.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {x y k : ℤ}

theorem uniform.bound (h : uniform A B) (hs : pairs A B k = {(x,y)})
    {a b : ℤ} (ha : a ∈ A.labels) (hb : b ∈ B.labels) :
    A.p a * B.p b ≤ A.p x * B.p y := by
  have h₁ : (pairs A B (a+b)).Nonempty := ⟨_,mem_pairs.mpr ⟨ha,hb,rfl⟩⟩
  have h₂ : (pairs A B k).Nonempty := hs.symm ▸ singleton_nonempty _
  exact (mass_ge ha hb).trans_eq ((h _ _ h₁ h₂).trans (singleton_mass hs))

theorem uniform.maximal (h : uniform A B) (hs : pairs A B k = {(x,y)}) :
    x ∉ A.light ∧ y ∉ B.light := by
  have he := mem_pairs.mp (show (x,y) ∈ pairs A B k by simp [hs])
  constructor
  · intro hx
    obtain ⟨_,a,ha,hp⟩ := mem_filter.mp hx
    exact (h.bound hs ha he.2.1).not_gt (mul_lt_mul_of_pos_right hp (B.pos _ he.2.1))
  · intro hy
    obtain ⟨_,b,hb,hp⟩ := mem_filter.mp hy
    exact (h.bound hs he.1 hb).not_gt (mul_lt_mul_of_pos_left hp (A.pos _ he.1))

theorem Die.light_bound (A : Die) (hc : 2 ≤ A.labels.card)
    (h₁ : A.labels.min' A.nonempty ∉ A.light) (h₂ : A.labels.max' A.nonempty ∉ A.light) :
    A.light.card + 2 ≤ A.labels.card := by
  have hn : A.labels.min' A.nonempty ≠ A.labels.max' A.nonempty := by
    intro he
    have h : A.labels ⊆ {A.labels.max' A.nonempty} := by
      intro i hi
      exact mem_singleton.mpr (le_antisymm (A.labels.le_max' i hi) (he ▸ A.labels.min'_le i hi))
    have := card_le_card h
    rw [card_singleton] at this
    omega
  have hs : insert (A.labels.min' A.nonempty) (insert (A.labels.max' A.nonempty) A.light) ⊆
      A.labels :=
    insert_subset (min'_mem ..) (insert_subset (max'_mem ..) (filter_subset ..))
  have := card_le_card hs
  rw [card_insert_of_notMem (by simp [hn,h₁]),card_insert_of_notMem h₂] at this
  exact this

theorem uniform.light_bound (h : uniform A B) (ha : 2 ≤ A.labels.card)
    (hb : 2 ≤ B.labels.card) (hs : A.labels.card + B.labels.card ≤ 11) :
    A.light.card + B.light.card ≤ 7 := by
  have hl := h.maximal (least A B)
  have hr := h.maximal (greatest A B)
  have := A.light_bound ha hl.1 hr.1
  have := B.light_bound hb hl.2 hr.2
  omega

end Letac
