module

public import DiceCrossing.LetacValues.Half
public import DiceCrossing.LetacValues.Triple

@[expose] public section
noncomputable section
namespace Letac
open Finset Counts
variable {A B : Die} {k : ℤ} {p q r : ℤ × ℤ}

def thin (A B : Die) : Prop := ∀ k, (pairs A B k).card ≤ 2

theorem thin.swap (t : thin A B) : thin B A := by
  intro k
  apply le_trans _ (t k)
  refine card_le_card_of_injOn Prod.swap ?_ Prod.swap_injective.injOn
  rintro ⟨x,y⟩ h
  exact mem_swap h

theorem diagonal_swap (hp : p ∈ diagonal A B k) : p.swap ∈ diagonal B A (-k) := by
  rcases p with ⟨x,y⟩
  obtain ⟨hx,hy,hk⟩ := mem_diagonal.mp hp
  exact mem_diagonal.mpr ⟨hy,hx,by omega⟩

theorem uniform.weight_range (h : uniform A B) {x : ℤ} (hx : x ∈ A.labels) :
    0 < A.weight x ∧ A.weight x ≤ 1 := by
  by_cases he : x ∈ A.light
  · exact ⟨(h.fraction he).1,(h.fraction he).2.le⟩
  · simp [h.unit hx he]

theorem uniform.sum_pair (h : uniform A B) (t : thin A B)
    (hp : p ∈ pairs A B k) (hq : q ∈ pairs A B k) (hn : p ≠ q) :
    A.weight p.1 * B.weight p.2 + A.weight q.1 * B.weight q.2 = 1 := by
  have hs : pairs A B k = {p,q} :=
    (eq_of_subset_of_card_le (insert_subset hp (singleton_subset_iff.mpr hq))
      ((t k).trans (by simp [hn]))).symm
  have he := h.normalized (show (pairs A B k).Nonempty from ⟨p,hp⟩)
  rw [hs,Finset.sum_pair hn] at he
  exact he

/-- Cross two pairs of a common difference to get a complete sum fiber. -/
theorem uniform.cross_pair (h : uniform A B) (t : thin A B)
    (hp : p ∈ diagonal A B k) (hq : q ∈ diagonal A B k) (hn : p ≠ q) :
    A.weight p.1 * B.weight q.2 + A.weight q.1 * B.weight p.2 = 1 := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  obtain ⟨hx,hy,hxy⟩ := mem_diagonal.mp hp
  obtain ⟨hu,hv,huv⟩ := mem_diagonal.mp hq
  exact h.sum_pair t (p:=(x,v)) (q:=(u,y)) (k:=x+v)
    (mem_pairs.mpr ⟨hx,hv,rfl⟩) (mem_pairs.mpr ⟨hu,hy,by omega⟩)
    (fun he ↦ hn (Prod.ext (Prod.mk.inj he).1 (Prod.mk.inj he).2.symm))

theorem uniform.separate (h : uniform A B) (t : thin A B)
    (hp : p ∈ diagonal A B k) (hq : q ∈ diagonal A B k) (hr : r ∈ diagonal A B k)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    A.weight p.1 ≠ A.weight q.1 := by
  intro he
  have e := h.cross_pair t hp hq hpq
  have e₁ := h.cross_pair t hp hr hpr
  have e₂ := h.cross_pair t hq hr hqr
  rw [he] at e₁
  have hrp := (mem_product.mp (mem_filter.mp hr).1).1
  have hp' := mem_product.mp (mem_filter.mp hp).1
  have hy := mul_left_cancel₀ (h.weight_range hrp).1.ne'
    (add_left_cancel (e₁.trans e₂.symm))
  rw [← he,← hy] at e
  exact h.not_half hp'.1 hp'.2 e

end Letac
