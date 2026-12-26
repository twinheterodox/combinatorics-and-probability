module
public import ArrowTime.TileDecoder
@[expose] public section

/-! A chain of differences. The end states differ by the label, and
a tail shift can move its entire effect to any one unread link. -/

noncomputable section
open Finset
namespace ArrowTime.Chain

variable {w L q k M : ℕ} (a : Fin q ↪ Site w L)

def label (c : Bool) : Bit := if c then 1 else 0

def state (c : Bool) (z : Site w L → Bit) (i : ℕ) : Bit :=
  if h : i < q then (if i = 0 then 0 else z (a ⟨i,h⟩)) else label c

def link (c : Bool) (z : Site w L → Bit) (b : Fin q) :=
  state a c z (b.val+1) - state a c z b.val

def test (v : Fin q → Bit) : Bool := toBool (∑ b, v b)

theorem telescope (hq : 0 < q) (c : Bool) (z : Site w L → Bit) :
    test (link a c z) = c := by
  have eq : ∑ b, link a c z b = label c := by
    rw [show (∑ b, link a c z b) =
      ∑ i ∈ range q, (state a c z (i+1) - state a c z i) from
        Fin.sum_univ_eq_sum_range (fun i => state a c z (i+1) - state a c z i) q,
      sum_range_sub]
    simp [state,hq]
  rw [test,eq]
  exact (show ∀ c, toBool (label c) = c by decide) c

def step (d : Fin q) (i : ℕ) : Bit := if d.val < i then 1 else 0

def tailShift (d : Fin q) (j : Site w L) : Bit :=
  Function.extend a (fun b => step d b.val) (fun _ => 0) j

theorem shifted (d : Fin q) (c : Bool) (z : Site w L → Bit) (i : ℕ) :
    state a c (z + tailShift a d) i = step d i + state a (!c) z i := by
  by_cases h : i < q
  · by_cases e : i = 0
    · subst i; simp [state,h,step]
    simp only [state,dite_eq_left h,ite_eq_right e,Pi.add_apply,tailShift,
      a.injective.extend_apply]
    exact add_comm _ _
  have lt : d.val < i := lt_of_lt_of_le d.isLt (le_of_not_gt h)
  simp only [state,dite_eq_right h,step,ite_eq_left lt]
  exact (show ∀ c, label c = 1 + label (!c) by decide) c

theorem shield (small : 16*k < M*q) : Code.Shield (link a) M k := by
  intro T h
  have size : T.card < q := lt_of_not_ge fun e =>
    small.not_ge ((Nat.mul_le_mul_left M e).trans h)
  obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (univ : Finset (Fin q)).card by simpa)
  refine ⟨tailShift a d,fun b => step d (b.val+1) - step d b.val,?_,?_⟩
  · intro b hb
    have ne : d.val ≠ b.val := fun e => hd ((Fin.ext e).symm ▸ hb)
    have eq : d.val < b.val+1 ↔ d.val < b.val := by omega
    simp only [step,eq,sub_self]
  intro c z b
  rw [link,link,shifted,shifted]
  exact add_sub_add_comm _ _ _ _

end ArrowTime.Chain
