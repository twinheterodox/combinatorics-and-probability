module

public import DiceCrossing.RecordRow

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls
variable {A B : Die}

namespace Hand
variable (t : Hand A)

def kind (i : ℤ) : ℕ := if A.weight i=1 then 0 else if A.weight i=t.a then 1 else 2

def val (x : ℕ) : ℝ := if x=0 then 1 else if x=1 then t.a else t.u

theorem kind_lt (i : ℤ) : t.kind i < 3 := by unfold kind; split_ifs <;> decide

theorem kind_eq {i : ℤ} (hi : i ∈ A.labels) (x : ℕ) (hx : x<3) :
    t.kind i = x ↔ A.weight i = t.val x := by
  have p := t.small.2.ne
  have q := t.other.2.ne
  have r := t.ne
  rcases t.all i hi with h|h|h <;> interval_cases x <;>
    simp [kind,val,h,p,q,r,Ne.symm p,Ne.symm q,Ne.symm r]

theorem val_kind {i : ℤ} (hi : i ∈ A.labels) : t.val (t.kind i) = A.weight i :=
  ((t.kind_eq hi _ (t.kind_lt i)).mp rfl).symm

theorem kind_onto (x : ℕ) (hx : x<3) : ∃ i ∈ A.labels, t.kind i=x := by
  interval_cases x
  · exact ⟨base A,min'_mem ..,by simp [kind,t.left]⟩
  · obtain ⟨hi,he⟩ := bit_one.mp t.first
    exact ⟨_,hi,(t.kind_eq hi _ (by decide)).mpr he⟩
  obtain ⟨hi,he⟩ := bit_one.mp t.second
  exact ⟨_,hi,(t.kind_eq hi _ (by decide)).mpr he⟩

end Hand

namespace Deal
variable (d : Deal A B)

def colors : Cross.Coloring A B where
  tag p := 3*d.t.kind p.1 + d.s.kind p.2
  bound p := by have := d.t.kind_lt p.1; have := d.s.kind_lt p.2; omega
  cross_cell i j u v := by
    have := d.s.kind_lt j
    have := d.s.kind_lt v
    simp only [Cross.crossCell]
    omega

theorem onto (n : ℕ) (hn : n < 9) : ∃ i ∈ A.labels, ∃ j ∈ B.labels, d.colors.tag (i,j) = n := by
  obtain ⟨i,hi,h⟩ := d.t.kind_onto (n/3) (by omega)
  obtain ⟨j,hj,k⟩ := d.s.kind_onto (n%3) (by omega)
  exact ⟨i,hi,j,hj,by simp only [colors,h,k]; omega⟩

def tags (k : ℤ) := Cross.types d.colors.tag (pairs A B k)

theorem baseTags : ∃ k, (pairs A B k).Nonempty ∧ d.tags k = [0] := by
  refine ⟨base A + base B,?_,?_⟩
  · rw [base,base,least]; exact singleton_nonempty _
  have e : pairs A B (base A+base B) = {(base A,base B)} := least ..
  simp [tags,e,Cross.types,colors,Hand.kind,d.t.left,d.s.left]

end Deal
end DiceCrossing
