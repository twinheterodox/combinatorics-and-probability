module

public import DiceCrossing.CrossEliminate

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac

def record (s : List ℕ) : Row :=
  ⟨s.count 3,s.count 1,s.count 6,s.count 2,s.count 4,s.count 7,s.count 5,s.count 8⟩

theorem Row.perm (w : Row) : w.code.Perm w.raw := List.Perm.refl _

theorem Row.record_code (w : Row) : record w.code = w := by
  simp [record,w.perm.count_eq,raw,List.count_replicate]

theorem Row.length (w : Row) : w.raw.length = w.size := by
  simp [raw,size]; omega

theorem order_codes {s t : List ℕ} (e : s.Perm t) :
    s.mergeSort (fun i j => decide (i ≤ j)) = t.mergeSort (fun i j => decide (i ≤ j)) := by
  exact List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' _ _) (List.pairwise_mergeSort' _ _)
    ((List.mergeSort_perm _ _).trans (e.trans (List.mergeSort_perm _ _).symm))

theorem read_perm {s : List ℕ} (h : ∀ i ∈ s, i < 9) (h0 : 0 ∉ s) :
    s.Perm (record s).raw := by
  apply List.perm_iff_count.mpr
  intro i
  by_cases hi : i < 9
  · interval_cases i <;> simp [record,Row.raw,List.count_replicate,List.count_eq_zero_of_not_mem h0]
  have ni : i ∉ s := fun hx => hi (h i hx)
  have nb : i ∉ (record s).raw := by
    simp [Row.raw,List.mem_replicate]; omega
  rw [List.count_eq_zero_of_not_mem ni,List.count_eq_zero_of_not_mem nb]

theorem row_code {A B : Die} (D : Cross.Coloring A B) {S : Finset Cross.Roll}
    (h0 : 0 ∉ Cross.types D.tag S) :
    Cross.types D.tag S = (record (Cross.types D.tag S)).code := by
  have b (i) (hi : i ∈ Cross.types D.tag S) : i < 9 := by
    obtain ⟨x,_,rfl⟩ := Cross.mem_types.mp hi
    exact D.bound _
  apply List.Perm.eq_of_pairwise' (r:=fun i j : ℕ => i ≤ j) _ _ (read_perm b h0)
  · exact List.pairwise_mergeSort' _ _
  simp only [Row.raw,List.pairwise_append,List.mem_replicate,List.mem_append,List.pairwise_replicate_of_refl]
  and_intros <;> intros <;> first | trivial | omega

end DiceCrossing
