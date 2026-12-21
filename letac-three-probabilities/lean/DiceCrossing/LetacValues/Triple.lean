module

public import DiceCrossing.LetacValues.Two

@[expose] public section
noncomputable section
namespace Letac
open Finset Counts
variable {A B : Die}

def diagonal (A B : Die) (k : ℤ) :=
  (A.labels ×ˢ B.labels).filter fun t ↦ t.1-t.2=k

theorem mem_diagonal {x y k : ℤ} :
    (x,y) ∈ diagonal A B k ↔ x ∈ A.labels ∧ y ∈ B.labels ∧ x-y=k := by
  simp [diagonal,and_assoc]

/-- When the partner map misses one second label, a collision gives a
difference triple through x. -/
theorem missed {x m : ℤ} (hx : x ∈ A.light) (hm : m ∈ B.labels)
    (partners : ∀ j ∈ B.labels,
      ∃ v, v ∈ B.labels.erase m ∧ v ≠ j ∧ x+j-v ∈ A.labels) :
    ∃ k j, (x,j) ∈ diagonal A B k ∧ 3 ≤ (diagonal A B k).card := by
  classical
  choose! v hv using partners
  have hc : (B.labels.erase m).card < B.labels.card := card_erase_lt_of_mem hm
  obtain ⟨i,hi,j,hj,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f:=v) (fun y hy ↦ (hv y hy).1)
  obtain ⟨hei,hvi,hui⟩ := hv i hi
  obtain ⟨_,hvj,huj⟩ := hv j hj
  rw [← he] at huj hvj
  let k := x-v i
  have h₀ : (x,v i) ∈ diagonal A B k :=
    mem_diagonal.mpr ⟨light_sub A hx,(mem_erase.mp hei).2,rfl⟩
  have h₁ : (x+i-v i,i) ∈ diagonal A B k := mem_diagonal.mpr ⟨hui,hi,by dsimp [k]; omega⟩
  have h₂ : (x+j-v i,j) ∈ diagonal A B k := mem_diagonal.mpr ⟨huj,hj,by dsimp [k]; omega⟩
  have sub : {(x,v i),(x+i-v i,i),(x+j-v i,j)} ⊆ diagonal A B k :=
    insert_subset h₀ (insert_subset h₁ (singleton_subset_iff.mpr h₂))
  refine ⟨k,v i,h₀,le_trans ?_ (card_le_card sub)⟩
  simp [card_insert_of_notMem,Prod.mk.injEq,hvi,hvj,hn]

/-- The first lighter label belongs to a difference with at least three pairs.
The partner of a pair in that row can never use the greatest second label. -/
theorem uniform.triple (h : uniform A B) (ha : A.light.Nonempty) :
    ∃ k j, (A.light.min' ha,j) ∈ diagonal A B k ∧ 3 ≤ (diagonal A B k).card := by
  classical
  let x := A.light.min' ha
  let m := B.labels.max' B.nonempty
  have hx : x ∈ A.light := min'_mem ..
  have hm : m ∈ B.labels := max'_mem ..
  have partners (j) (hj : j ∈ B.labels) :
      ∃ v, v ∈ B.labels.erase m ∧ v ≠ j ∧ x+j-v ∈ A.labels := by
    obtain ⟨u,v,ht,hn⟩ := h.competitor hx hj
    obtain ⟨hu,hv,he⟩ := mem_pairs.mp ht
    have hvj : v ≠ j := fun e ↦ hn (Prod.ext (by dsimp; omega) e)
    refine ⟨v,mem_erase.mpr ⟨?_,hv⟩,hvj,by rwa [show x+j-v=u by omega]⟩
    intro ev
    have hjm : j ≤ v := ev.symm ▸ (show j ≤ m from B.labels.le_max' _ hj)
    have hnu : u ∉ A.light := by
      intro hu'
      have : x ≤ u := A.light.min'_le _ hu'
      omega
    have hh := h.unique ht hnu (ev.symm ▸ (show m ∉ B.light from (h.maximal (greatest A B)).2))
    have t : (x,j) ∈ pairs A B (x+j) := mem_pairs.mpr ⟨light_sub A hx,hj,rfl⟩
    rw [hh,mem_singleton] at t
    exact hn t.symm
  exact missed hx hm partners

/-- The last lighter label belongs to a difference with at least three pairs.
The partner of a pair in that row can never use the least second label. -/
theorem uniform.last_triple (h : uniform A B) (ha : A.light.Nonempty) :
    ∃ k j, (A.light.max' ha,j) ∈ diagonal A B k ∧ 3 ≤ (diagonal A B k).card := by
  classical
  let x := A.light.max' ha
  let m := B.labels.min' B.nonempty
  have hx : x ∈ A.light := max'_mem ..
  have hm : m ∈ B.labels := min'_mem ..
  have partners (j) (hj : j ∈ B.labels) :
      ∃ v, v ∈ B.labels.erase m ∧ v ≠ j ∧ x+j-v ∈ A.labels := by
    obtain ⟨u,v,ht,hn⟩ := h.competitor hx hj
    obtain ⟨hu,hv,he⟩ := mem_pairs.mp ht
    have hvj : v ≠ j := fun e ↦ hn (Prod.ext (by dsimp; omega) e)
    refine ⟨v,mem_erase.mpr ⟨?_,hv⟩,hvj,by rwa [show x+j-v=u by omega]⟩
    intro ev
    have hjm : v ≤ j := ev.symm ▸ (show m ≤ j from B.labels.min'_le _ hj)
    have hnu : u ∉ A.light := by
      intro hu'
      have : u ≤ x := A.light.le_max' _ hu'
      omega
    have hh := h.unique ht hnu (ev.symm ▸ (show m ∉ B.light from (h.maximal (least A B)).2))
    have t : (x,j) ∈ pairs A B (x+j) := mem_pairs.mpr ⟨light_sub A hx,hj,rfl⟩
    rw [hh,mem_singleton] at t
    exact hn t.symm
  exact missed hx hm partners

end Letac
