module

public import DiceCrossing.LetacValues.Degree

@[expose] public section
noncomputable section
namespace Letac.Columns
open Finset

/-- A single non-unit weight at distance t, and a nonempty set D of
positive unit offsets. We only need the integrality of the output. -/
structure Recurrence (a : ℝ) (t r : ℤ) (D : Finset ℤ) (b : ℤ → ℝ) : Prop where
  pos : 0 < t
  offsets : ∀ u ∈ D, 0 < u
  first : r ∈ D
  least : ∀ u ∈ D, r ≤ u
  start : b 0 = 1
  gap : b r = 0
  neg : ∀ n, n < 0 → b n = 0
  equation : ∀ n, ∃ m : ℤ, b n = (m:ℝ) - a*b (n-t) - ∑ u ∈ D, b (n-u)

namespace Recurrence
variable {a : ℝ} {t r : ℤ} {D : Finset ℤ} {b : ℤ → ℝ} (h : Recurrence a t r D b)
include h

theorem below (j : ℕ) (n : ℤ) (hn : n < (j:ℤ)*t) : Below a j (b n) := by
  by_cases e : n < 0
  · rw [h.neg n e]
    exact Below.zero
  obtain _|j := j
  · simp at hn
    omega
  obtain ⟨m,he⟩ := h.equation n
  rw [he]
  apply Below.sub
  · apply (Below.int m).sub
    apply Below.shift
    apply below
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    omega
  · apply Below.sum
    intro u hu
    have := h.offsets u hu
    exact below (j+1) (n-u) (by omega)
termination_by (n+1).toNat
decreasing_by
  all_goals have := h.pos; omega

theorem at_multiple (j : ℕ) :
    Column a j ((-1)^j) (b (j*t)) := by
  induction j with
  | zero => simpa [h.start] using (Column.int (a:=a) 1)
  | succ j ih =>
    obtain ⟨m,he⟩ := h.equation ((↑(j+1:ℕ):ℤ)*t)
    have hs : Below a (j+1) (∑ u ∈ D, b ((↑(j+1:ℕ):ℤ)*t-u)) :=
      Below.sum (fun u hu ↦ h.below _ _ (sub_lt_self _ (h.offsets u hu)))
    rw [he,show (↑(j+1:ℕ):ℤ)*t-t=(j:ℤ)*t by push_cast;ring]
    have hc := ((Below.int (a:=a) (j:=j) m).column.sub ih.shift).sub hs.column
    rwa [show (0:ℤ)-(-1)^j-0=(-1)^(j+1) by ring] at hc

/-- The zero at r starts the second column. Subsequent values have the
additional contribution from the least offset. This works for any r>0. -/
theorem at_offset (j : ℕ) :
    Column a j (-(j:ℤ)*(-1)^j) (b (j*t+r)) := by
  induction j with
  | zero => simpa [h.gap] using (Column.int (a:=a) 0)
  | succ j ih =>
    let n := (↑(j+1:ℕ):ℤ)*t
    obtain ⟨m,he⟩ := h.equation (n+r)
    have hs : Below a (j+1) (∑ u ∈ D.erase r, b (n+r-u)) := by
      apply Below.sum
      intro u hu
      obtain ⟨hne,hu⟩ := mem_erase.mp hu
      have := h.least u hu
      apply h.below
      change _ < n
      omega
    have hm := h.at_multiple (j+1)
    have hd : n+r-t=(j:ℤ)*t+r := by dsimp [n];ring
    rw [he,hd,← add_sum_erase _ _ h.first,add_sub_cancel_right,← sub_sub]
    have hc := (((Below.int (a:=a) (j:=j) m).column.sub ih.shift).sub hm).sub hs.column
    rwa [show (0:ℤ)-(-(j:ℤ)*(-1)^j)-(-1)^(j+1)-0 = -(↑(j+1:ℕ):ℤ)*(-1)^(j+1)
      by push_cast;ring] at hc

end Recurrence
end Letac.Columns
