module

public import DiceCrossing.CrossClique

@[expose] public section
namespace DiceCrossing.Cross
open Letac Letac.Rolls Finset

def crossCell (i j : ℕ) := (i/3)*3+j%3

def Score.exchanged (w : Score) : Score where
  single := w.single
  pair i j := w.pair (crossCell i j) (crossCell j i)
  symm _ _ := w.symm _ _

def linked (r : Row) (i j : ℕ) :=
  if i=j then decide (2 ≤ r.count i) else r.contains i && r.contains j

theorem linked_symm (r : Row) (i j : ℕ) : linked r i j = linked r j i := by
  by_cases h : i=j
  · rw [h]
  simp [linked,h,Ne.symm h,Bool.and_comm]

def compatible (rows : List Row) : Graph where
  edge i j := rows.any (fun r ↦ linked r (crossCell i j) (crossCell j i))
  symm i j := by simp_rw [linked_symm _ (crossCell i j) (crossCell j i)]

theorem link {f : Roll → ℕ} {S : Finset Roll} {p q : Roll}
    (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
    linked (types f S) (f p) (f q) = true := by
  have h₁ := List.perm_cons_erase (mem_toList.mpr hp)
  have h₂ := List.perm_cons_erase ((List.mem_erase_of_ne hne.symm).mpr (mem_toList.mpr hq))
  have h := (types_perm f S).trans ((h₁.trans (h₂.cons p)).map f)
  by_cases he : f p = f q
  · rw [linked,ite_eq_left he,h.count_eq]
    simp [he]
  simp [linked,he,mem_types.mpr ⟨_,hp,rfl⟩,mem_types.mpr ⟨_,hq,rfl⟩]


namespace Score
variable (w : Score) (f : Roll → ℕ)

def stat (S : Finset Roll) :=
  ∑ p ∈ S, ∑ q ∈ S, if p=q then (0:ℤ) else w.pair (f p) (f q)

theorem twice (S : Finset Roll) :
    2*w.total (types f S) = 2*(∑ p ∈ S, w.single (f p)) + w.stat f S := by
  rw [w.total_perm (types_perm _ _)]
  induction S using Finset.induction_on with
  | empty => simp [stat,total]
  | @insert x S hx ih =>
    have hp := (toList_insert hx).map f
    have hs : w.stat f (insert x S) =
        2*(∑ y ∈ S, w.pair (f x) (f y)) + w.stat f S := by
      simp only [stat,sum_insert hx,ite_true,zero_add,sum_add_distrib]
      have hm : (∑ y ∈ S, if x=y then (0:ℤ) else w.pair (f x) (f y)) =
          ∑ y ∈ S, w.pair (f x) (f y) :=
        sum_congr rfl fun y hy ↦ ite_eq_right (by rintro rfl; contradiction)
      have hn : (∑ y ∈ S, if y=x then (0:ℤ) else w.pair (f y) (f x)) =
          ∑ y ∈ S, w.pair (f x) (f y) := by
        apply sum_congr rfl
        intro y hy
        rw [ite_eq_right (show y≠x by rintro rfl;contradiction),w.symm]
      rw [hm,hn]
      ring
    rw [w.total_perm hp,List.map_cons,total,margin,List.map_map,sum_map_toList,hs,sum_insert hx]
    simp only [Function.comp_apply]
    linarith

def part (S : Finset Roll) (g : Roll → ℤ) (k : ℤ) := S.filter (fun p ↦ g p = k)

theorem aggregate (S : Finset Roll) (g : Roll → ℤ) :
    2*(∑ k ∈ S.image g, w.total (types f (part S g k))) =
    2*(∑ p ∈ S, w.single (f p)) +
    ∑ t ∈ S ×ˢ S, if g t.1 = g t.2 ∧ t.1 ≠ t.2 then w.pair (f t.1) (f t.2) else 0 := by
  rw [mul_sum]
  simp only [twice,sum_add_distrib,← mul_sum]
  have he (z : Roll → ℤ) :
      ∑ k ∈ S.image g, ∑ t ∈ part S g k, z t = ∑ t ∈ S, z t :=
    sum_fiberwise_of_maps_to (fun _ h ↦ mem_image_of_mem g h) z
  rw [he,sum_product]
  conv_rhs =>
    rhs
    rw [← he]
  congr 1
  apply sum_congr rfl
  intro k hk
  unfold stat
  apply sum_congr rfl
  intro i hi
  have hi' := (mem_filter.mp hi).2
  rw [part,sum_filter]
  refine sum_congr rfl fun j hj ↦ ?_
  simp only [hi']
  split_ifs <;> first | rfl | tauto

end Score

end DiceCrossing.Cross
