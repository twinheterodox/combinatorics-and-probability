module

public import DiceCrossing.CrossGraph

@[expose] public section
namespace DiceCrossing.Cross
open Letac Letac.Rolls Finset

structure Coloring (A B : Die) where
  tag : Roll → ℕ
  bound : ∀ p, tag p < 9
  cross_cell : ∀ i j u v, crossCell (tag (i,j)) (tag (u,v)) = tag (i,v)

variable {A B : Die}

def Listed (D : Coloring A B) (rs : List Row) :=
  ∀ ⦃k⦄, (pairs A B k).Nonempty → types D.tag (pairs A B k) ∈ rs

theorem compatible_diff (D : Coloring A B)
    {rs : List Row} (valid : Listed D rs) (k : ℤ) :
    (compatible rs).clique (types (D.tag) (diagonal A B k)) := by
  apply ((compatible _).transport (types_perm _ _)).mpr
  rw [Graph.clique,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (nodup_toList _)
  rintro ⟨i,j⟩ ⟨u,v⟩ h₁ h₂ hn
  obtain ⟨hi,hj,he⟩ := mem_diagonal.mp (mem_toList.mp h₁)
  obtain ⟨hu,hv,hf⟩ := mem_diagonal.mp (mem_toList.mp h₂)
  have h₃ : (i,v) ∈ pairs A B (i+v) := mem_pairs.mpr ⟨hi,hv,rfl⟩
  have h₄ : (u,j) ∈ pairs A B (i+v) := mem_pairs.mpr ⟨hu,hj,by omega⟩
  have h₅ : (i,v) ≠ (u,j) := fun eq ↦ hn (Prod.ext (Prod.mk.inj eq).1 (Prod.mk.inj eq).2.symm)
  simp only [compatible,D.cross_cell]
  exact List.any_eq_true.mpr ⟨_,valid (show (pairs A B (i+v)).Nonempty from ⟨_,h₃⟩),
    link h₃ h₄ h₅⟩

def flipPair (t : Roll × Roll) : Roll × Roll := ((t.1.1,t.2.2),(t.2.1,t.1.2))

theorem crossing (w : Score) (D : Coloring A B) :
    ∑ k ∈ sums A B, w.total (types (D.tag) (pairs A B k)) =
    ∑ k ∈ diffs A B, w.exchanged.total (types (D.tag) (diagonal A B k)) := by
  let S := A.labels ×ˢ B.labels
  let f := D.tag
  let g := fun x : Roll ↦ x.1+x.2
  let h := fun x : Roll ↦ x.1-x.2
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  change 2*(∑ k ∈ S.image g,w.total (types f (Score.part S g k))) =
    2*(∑ k ∈ S.image h,w.exchanged.total (types f (Score.part S h k)))
  rw [Score.aggregate,Score.aggregate]
  congr 1
  have hm (t : Roll × Roll) (ht : t ∈ S ×ˢ S) : flipPair t ∈ S ×ˢ S := by
    simp only [S,flipPair,mem_product] at ht ⊢
    tauto
  refine sum_bij' (fun t _ ↦ flipPair t) (fun t _ ↦ flipPair t) hm hm
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
  rintro ⟨⟨i,j⟩,⟨u,v⟩⟩ _
  simp only [g,h,f,flipPair,ne_eq,Prod.mk.injEq,Score.exchanged,D.cross_cell]
  split_ifs <;> first | rfl | exfalso;omega

theorem in_sums {k : ℤ} (hk : k ∈ sums A B) : (pairs A B k).Nonempty := by
  obtain ⟨t,ht,he⟩ := mem_image.mp hk
  exact ⟨t,mem_filter.mpr ⟨ht,he⟩⟩

theorem valid_sum {i j : ℤ} (hi : i ∈ A.labels) (hj : j ∈ B.labels) :
    i+j ∈ sums A B := mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩

end DiceCrossing.Cross
