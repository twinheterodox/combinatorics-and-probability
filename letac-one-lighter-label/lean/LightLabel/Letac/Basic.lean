module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Letac
open Finset

/-- The support is explicit. Values of the weight function off the support are ignored. -/
structure Die where
  labels : Finset ℤ
  nonempty : labels.Nonempty
  p : ℤ → ℝ
  pos : ∀ x ∈ labels, 0 < p x
  total : ∑ x ∈ labels, p x = 1

def Die.fair (A : Die) : Prop := ∀ x ∈ A.labels, ∀ y ∈ A.labels, A.p x = A.p y

def Die.light (A : Die) := A.labels.filter fun x ↦ ∃ y ∈ A.labels, A.p x < A.p y

def pairs (A B : Die) (k : ℤ) :=
  (A.labels ×ˢ B.labels).filter (fun t ↦ t.1+t.2 = k)

def mass (A B : Die) (k : ℤ) :=
  ∑ t ∈ pairs A B k, A.p t.1 * B.p t.2

def uniform (A B : Die) : Prop :=
  ∀ k l, (pairs A B k).Nonempty → (pairs A B l).Nonempty → mass A B k = mass A B l

variable {A B : Die} {x y k : ℤ}

theorem mem_pairs : (x,y) ∈ pairs A B k ↔ x ∈ A.labels ∧ y ∈ B.labels ∧ x+y=k := by
  simp [pairs,and_assoc]

theorem mass_ge (hx : x ∈ A.labels) (hy : y ∈ B.labels) :
    A.p x * B.p y ≤ mass A B (x+y) := by
  exact single_le_sum (f := fun t : ℤ × ℤ ↦ A.p t.1 * B.p t.2)
    (fun ⟨u,v⟩ h ↦ mul_nonneg (A.pos u (mem_pairs.mp h).1).le (B.pos v (mem_pairs.mp h).2.1).le)
    (mem_pairs.mpr ⟨hx,hy,rfl⟩)

theorem singleton_mass (h : pairs A B k = {(x,y)}) : mass A B k = A.p x * B.p y := by
  simp [mass,h]

theorem least (A B : Die) :
    pairs A B (A.labels.min' A.nonempty + B.labels.min' B.nonempty) =
      {(A.labels.min' A.nonempty, B.labels.min' B.nonempty)} := by
  ext ⟨u,v⟩
  rw [mem_pairs,mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨hu,hv,he⟩
    have := A.labels.min'_le u hu
    have := B.labels.min'_le v hv
    omega
  · rintro ⟨rfl,rfl⟩
    exact ⟨min'_mem ..,min'_mem ..,rfl⟩

theorem greatest (A B : Die) :
    pairs A B (A.labels.max' A.nonempty + B.labels.max' B.nonempty) =
      {(A.labels.max' A.nonempty, B.labels.max' B.nonempty)} := by
  ext ⟨u,v⟩
  rw [mem_pairs,mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨hu,hv,he⟩
    have := A.labels.le_max' u hu
    have := B.labels.le_max' v hv
    omega
  · rintro ⟨rfl,rfl⟩
    exact ⟨max'_mem ..,max'_mem ..,rfl⟩

end Letac
