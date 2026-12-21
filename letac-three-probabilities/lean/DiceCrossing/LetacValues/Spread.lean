module

public import DiceCrossing.LetacValues.Cross

@[expose] public section
noncomputable section
namespace Letac
open Finset Counts
variable {A B : Die} {k : ℤ} {p q r : ℤ × ℤ}

def Die.values (A : Die) := A.light.image A.weight

theorem uniform.values_range (h : uniform A B) {a : ℝ} (ha : a ∈ A.values) :
    0 < a ∧ a < 1 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact h.fraction hi

theorem uniform.value (h : uniform A B) {x : ℤ} (hx : x ∈ A.labels) :
    A.weight x ∈ insert 1 A.values := by
  by_cases hm : x ∈ A.light
  · exact mem_insert_of_mem (mem_image_of_mem _ hm)
  · exact mem_insert.mpr (Or.inl (h.unit hx hm))

theorem uniform.ne_one (h : uniform A B) : (1:ℝ) ∉ A.values :=
  fun ha ↦ (lt_irrefl _ (h.values_range ha).2)

theorem uniform.spread (h : uniform A B) (t : thin A B)
    (hp : p ∈ diagonal A B k) (hq : q ∈ diagonal A B k) (hr : r ∈ diagonal A B k)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    A.weight p.1 ≠ A.weight q.1 ∧ A.weight p.1 ≠ A.weight r.1 ∧
    A.weight q.1 ≠ A.weight r.1 :=
  ⟨h.separate t hp hq hr hpq hpr hqr, h.separate t hp hr hq hpr hpq hqr.symm,
    h.separate t hq hr hp hqr hpq.symm hpr.symm⟩

theorem uniform.two_lighter_values (h : uniform A B) (t : thin A B) (ha : ¬ A.fair) :
    2 ≤ A.values.card := by
  have hn := card_pos.mp (Nat.pos_of_ne_zero (mt A.fair_iff.mpr ha))
  obtain ⟨k,_,_,hc⟩ := h.triple hn
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr⟩ := two_lt_card_iff.mp hc
  have mem {a} (hm : a ∈ diagonal A B k) := h.value (mem_product.mp (mem_filter.mp hm).1).1
  have card : 2 < (insert 1 A.values).card :=
    two_lt_card_iff.mpr ⟨_,_,_,mem hp,mem hq,mem hr,h.spread t hp hq hr hpq hpr hqr⟩
  rwa [card_insert_of_notMem h.ne_one,Nat.lt_succ_iff] at card

/-- If a difference triple uses a unit on the first die, every second weight is light. -/
theorem uniform.opposite (h : uniform A B) (t : thin A B)
    (hp : p ∈ diagonal A B k) (hq : q ∈ diagonal A B k) (hr : r ∈ diagonal A B k)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (u : A.weight p.1 = 1) :
    B.weight p.2 ∈ B.values ∧ B.weight q.2 ∈ B.values ∧ B.weight r.2 ∈ B.values := by
  have bound {d} (hd : d ∈ diagonal A B k) :=
    And.intro (h.weight_range (mem_product.mp (mem_filter.mp hd).1).1).1
      (h.swap.weight_range (mem_product.mp (mem_filter.mp hd).1).2).1
  have e := h.cross_pair t hp hq hpq
  have f := h.cross_pair t hp hr hpr
  have g := h.cross_pair t hq hr hqr
  rw [u,one_mul] at e f
  have lower {d} (hd : d ∈ diagonal A B k) (hne : B.weight d.2 ≠ 1) :
      B.weight d.2 ∈ B.values :=
    (mem_insert.mp (h.swap.value (mem_product.mp (mem_filter.mp hd).1).2)).resolve_left hne
  refine ⟨lower hp ?_,lower hq ?_,lower hr ?_⟩
  · intro he
    rw [he,mul_one] at e f
    have eq := congrArg₂ (· * ·) e f
    nlinarith [mul_pos (bound hq).1 (bound hr).1,mul_pos (bound hq).2 (bound hr).2]
  · intro he
    linarith [mul_pos (bound hq).1 (bound hp).2]
  · intro he
    linarith [mul_pos (bound hr).1 (bound hp).2]

end Letac
