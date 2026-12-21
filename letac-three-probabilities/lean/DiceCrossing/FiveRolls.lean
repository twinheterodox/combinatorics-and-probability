module

public import DiceCrossing.JointCopy
public import DiceCrossing.MiddleDone
public import DiceCrossing.LastDone
public import DiceCrossing.Letac.Support

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls
variable {A B : Die}

theorem Deal.contradiction (d : Deal A B) (ha : three A) (hb : three B)
    (four : Deal.few A B) : False := by
  obtain ⟨_,law⟩ := d.law ha hb
  rcases d.middle_bound.lt_or_eq with h|h
  · exact d.early_done four law h
  have q := d.order
  rcases lt_or_eq_of_le (show 2*d.t.f ≤ d.s.p by omega) with q'|q'
  · rcases lt_trichotomy d.s.p (3*d.t.f) with x|x|x
    · exact d.middle_done four law h q' x
    · exact d.equal_done four law h x
    exact d.last_done four law h x
  exact d.no_joint four law h q'.symm

theorem five_for_unfair (h : Letac.uniform A B) (ha : three A) (hb : three B)
    (hn : ¬ A.fair ∨ ¬ B.fair) : ∃ k : ℤ, 5 ≤ (pairs A B k).card := by
  by_contra! c
  have n : ¬ A.fair := hn.elim id (fun e => mt h.fair_iff.mp e)
  rcases fit h ha hb n with hd|hd
  · obtain ⟨d⟩ := hd
    exact d.contradiction ha hb (fun k => Nat.le_of_lt_succ (c k))
  obtain ⟨d⟩ := hd
  apply d.contradiction hb ha
  intro k
  have eq : (pairs B A k).card = (pairs A B k).card :=
    card_bij' (fun t _ => t.swap) (fun t _ => t.swap)
      (fun ⟨_,_⟩ m => mem_swap m) (fun ⟨_,_⟩ m => mem_swap m)
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [eq]
  exact Nat.le_of_lt_succ (c k)

theorem fair_and_unique (h : Letac.uniform A B) (ha : three A) (hb : three B)
    (bound : ∀ k : ℤ, (pairs A B k).card ≤ 4) :
    A.fair ∧ B.fair ∧ ∀ k : ℤ, (pairs A B k).Nonempty → (pairs A B k).card = 1 := by
  have f : A.fair := by
    by_contra n
    obtain ⟨k,b⟩ := five_for_unfair h ha hb (Or.inl n)
    exact (by decide : ¬ 5 ≤ 4) (b.trans (bound k))
  refine ⟨f,h.fair_iff.mp f,?_⟩
  rintro k ⟨⟨x,y⟩,m⟩
  rw [(h.distinct f).single m,card_singleton]

end DiceCrossing
