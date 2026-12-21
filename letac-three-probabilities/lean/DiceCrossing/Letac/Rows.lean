module

public import DiceCrossing.Letac.Positions
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {k x y : ℤ}

def Die.weight (A : Die) (x : ℤ) := A.p x / A.p (A.labels.min' A.nonempty)

theorem uniform.unit (h : uniform A B) (hx : x ∈ A.labels) (h₀ : x ∉ A.light) :
    A.weight x = 1 := by
  have hm := h.maximal (least A B)
  have he := le_antisymm (Die.le_maximal (min'_mem ..) hm.1 hx)
    (Die.le_maximal hx h₀ (min'_mem ..))
  unfold Die.weight
  rw [he,div_self (A.pos _ (min'_mem ..)).ne']

theorem uniform.fraction (h : uniform A B) (hx : x ∈ A.light) :
    0 < A.weight x ∧ A.weight x < 1 := by
  obtain ⟨hx',u,hu,hp⟩ := mem_filter.mp hx
  have hm := (h.maximal (least A B)).1
  have hpos := A.pos _ (min'_mem _ A.nonempty)
  exact ⟨div_pos (A.pos _ hx') hpos,(div_lt_one hpos).mpr
    (hp.trans_le (Die.le_maximal (min'_mem ..) hm hu))⟩

def mixed (A B : Die) (k : ℤ) :=
  (pairs A B k).filter (fun t ↦ t.1 ∈ A.light ∨ t.2 ∈ B.light)

/-- All products with a light partner, including the terms with exactly one such partner. -/
def row (A B : Die) (k : ℤ) :=
  ∑ t ∈ mixed A B k, A.weight t.1 * B.weight t.2

theorem uniform.all_mixed (h : uniform A B) (hn : (mixed A B k).Nonempty) :
    mixed A B k = pairs A B k := by
  obtain ⟨⟨u,v⟩,hu⟩ := hn
  obtain ⟨hm,hf⟩ := mem_filter.mp hu
  apply filter_eq_self.mpr
  rintro ⟨x,y⟩ he
  by_contra! hl
  have hs := h.unique he hl.1 hl.2
  rw [hs,mem_singleton,Prod.mk.injEq] at hm
  obtain ⟨rfl,rfl⟩ := hm
  exact hf.elim hl.1 hl.2

theorem uniform.normalized (h : uniform A B) (hn : (pairs A B k).Nonempty) :
    ∑ t ∈ pairs A B k, A.weight t.1 * B.weight t.2 = 1 := by
  have hq := least A B
  have he := (h _ _ hn (hq.symm ▸ singleton_nonempty _)).trans (singleton_mass hq)
  simp only [Die.weight,div_mul_div_comm]
  simp only [div_eq_mul_inv,← sum_mul]
  unfold mass at he
  rw [he,mul_inv_cancel₀ (mul_pos (A.pos _ (min'_mem ..)) (B.pos _ (min'_mem ..))).ne']

theorem uniform.row_one (h : uniform A B) (hn : (mixed A B k).Nonempty) : row A B k = 1 := by
  have he := h.all_mixed hn
  rw [row,he]
  exact h.normalized (he ▸ hn)

theorem uniform.row_zero_or_one (h : uniform A B) (k : ℤ) : row A B k = 0 ∨ row A B k = 1 := by
  by_cases hn : (mixed A B k).Nonempty
  · exact Or.inr (h.row_one hn)
  · left
    simp [row,not_nonempty_iff_eq_empty.mp hn]

theorem uniform.product_row (h : uniform A B) (hx : x ∈ A.light) (hy : y ∈ B.light) :
    row A B (x+y) = 1 := by
  exact h.row_one ⟨(x,y),mem_filter.mpr
    ⟨mem_pairs.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1,rfl⟩,Or.inl hx⟩⟩

end Letac
