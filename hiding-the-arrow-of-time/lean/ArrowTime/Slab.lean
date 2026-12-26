module
public import ArrowTime.Omission
@[expose] public section

/-! Remove at most two bands of r columns when extending the observed
prefix across a cut. The margin at the right is recovered by extending
the final slab beyond the rectangle. This also covers overlapping bands. -/

noncomputable section
open Finset
open Real (log)
namespace ArrowTime

variable {w L r k : ℕ}

theorem columns_card (T : Finset (Site w L)) (c d : ℕ)
    (bound : ∀ i ∈ T, c ≤ i.2.val ∧ i.2.val < c + d) : T.card ≤ w * d := by
  let enc : ↥T → Fin w × Fin d := fun i =>
    (i.val.1, ⟨i.val.2.val - c, by have := bound _ i.property; omega⟩)
  have inj : Function.Injective enc := by
    intro i j e
    apply Subtype.ext
    refine Prod.ext (congrArg (fun t : Fin w × Fin d => t.1) e) ?_
    apply Fin.ext
    have hi := bound _ i.property
    have hj := bound _ j.property
    have he : i.val.2.val - c = j.val.2.val - c := congrArg (fun t => t.2.val) e
    omega
  simpa using Fintype.card_le_of_injective enc inj

def cut (r c : ℕ) : Finset (Site w L) := univ.filter fun i => i.2.val + r < c

theorem mem_cut (r c : ℕ) (i : Site w L) : i ∈ cut r c ↔ i.2.val + r < c := by
  simp [cut]

theorem nearby_col (i j : Site w L) (h : j ∈ neighborhood r i) :
    j.2.val ≤ i.2.val + r ∧ i.2.val ≤ j.2.val + r :=
  (mem_filter.mp (mem_filter.mp h).1).2

namespace SharedRule.Stationary
variable {S : Site w L → Type} [∀ i, Fintype (S i)] {a : SharedRule S r}
variable {π : Frame w L → ℝ} (h : a.Stationary π) (blind : PairBlind (a.joint π) k)

include h blind

theorem cut_step (c d : ℕ) (small : w * d ≤ k) :
    gap (a.joint π) (a.logPart (cut r (c+d))) ≤
      gap (a.joint π) (a.logPart (cut r c)) + (w : ℝ) * (2*r) * log 100 := by
  let B : Finset (Site w L) := univ.filter fun i => c + r ≤ i.2.val ∧ i.2.val + r < c + d
  let J : Finset (Site w L) := univ.filter fun i => c ≤ i.2.val ∧ i.2.val < c + d
  have memB (i : Site w L) : i ∈ B ↔ c + r ≤ i.2.val ∧ i.2.val + r < c + d := by simp [B]
  have memJ (i : Site w L) : i ∈ J ↔ c ≤ i.2.val ∧ i.2.val < c + d := by simp [J]
  have size : J.card ≤ k := (columns_card J c d (fun i => (memJ i).mp)).trans small
  have inside : ∀ i ∈ B, neighborhood r i ⊆ J := by
    intro i hi j hj
    rw [memJ]
    have := nearby_col i j hj
    rw [memB] at hi
    omega
  have zero := logPart_gap_zero blind J size inside
  have dis : Disjoint (cut r c) B := by
    apply disjoint_left.mpr
    intro i hi hb
    rw [mem_cut] at hi
    rw [memB] at hb
    omega
  have left : ∀ i ∈ cut r c, neighborhood r i ⊆ (cut 0 c : Finset (Site w L)) := by
    intro i hi j hj
    rw [mem_cut] at hi ⊢
    have := nearby_col i j hj
    omega
  have right : ∀ i ∈ B, ∀ j ∈ neighborhood r i, j ∉ cut 0 c := by
    intro i hi j hj
    rw [memB] at hi
    rw [mem_cut]
    have := nearby_col i j hj
    omega
  have e := a.logPart_factor (cut 0 c) dis left right
  have sub : cut r c ∪ B ⊆ cut r (c+d) := by
    intro i hi
    rw [mem_union, mem_cut, memB] at hi
    rw [mem_cut]
    omega
  have cost : (cut r (c+d) \ (cut r c ∪ B)).card ≤ w * (2*r) := by
    apply columns_card _ (c-r) (2*r)
    intro i hi
    rw [mem_sdiff, mem_cut, mem_union, mem_cut, memB] at hi
    omega
  have om := h.omission sub
  rw [e, gap_add, zero, add_zero] at om
  apply om.trans
  gcongr

  exact_mod_cast cost

theorem cut_bound (d t : ℕ) (small : w * d ≤ k) :
    gap (a.joint π) (a.logPart (cut r (t*d))) ≤ (t : ℝ) * w * (2*r) * log 100 := by
  induction t with
  | zero =>
    have e : (cut r 0 : Finset (Site w L)) = ∅ := by ext i; simp [mem_cut]
    simp [e, gap, logPart, likelihood_empty]
  | succ t ih =>
    rw [Nat.succ_mul]
    apply (h.cut_step blind (t*d) d small).trans
    push_cast
    linarith

theorem slab_bound (d t : ℕ) (small : w * d ≤ k) (cover : L + r ≤ t * d) :
    info (a.joint π) ≤ (t : ℝ) * w * (2*r) * log 100 := by
  have e : (cut r (t*d) : Finset (Site w L)) = univ := by
    ext i
    simp only [mem_cut, mem_univ, iff_true]
    omega
  rw [h.info_eq, ← e]
  exact h.cut_bound blind d t small

end SharedRule.Stationary
end ArrowTime
