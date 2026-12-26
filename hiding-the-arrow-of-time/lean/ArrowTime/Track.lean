module
public import ArrowTime.Rays
@[expose] public section

/-! Unbranched wires keep their value, including through a crossing
with a wire in another lane. A zero-length wire needs no equation. -/
noncomputable section
open Finset
namespace ArrowTime.Layout

structure Track where
  ray : Ray
  lane : Layer
  width : ℕ
  len : ℕ
  pin : Pixel → Pin

namespace Track
variable (w : Track)

def row (i : ℕ) : Line := ⟨w.ray.atPos i,w.lane,w.width,
  [w.pin (w.ray.atPos i),w.pin (w.ray.atPos (i+1))],0⟩

def net := (range w.len).image w.row

theorem strip : Strip w.ray w.len w.width w.row := fun _ _ => ⟨rfl,rfl⟩

theorem pair (x : State) (p q : Pin) :
    (0 + ([p,q].map x).sum : Bit) = 0 ↔ x p = x q := by
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,zero_add]
  exact ⟨fun h => add_right_cancel (h.trans (bit_dbl _).symm),
    fun h => by rw [h,bit_dbl]⟩

theorem constant {x : State} (ok : Solves w.net x) {i : ℕ} (hi : i ≤ w.len) :
    x (w.pin (w.ray.atPos i)) = x (w.pin (w.ray.atPos 0)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have a := ok _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
    exact ((pair x _ _).mp a).symm.trans (ih (by omega))

theorem extend {x : State} {b : Bit} (eq : ∀ p, x (w.pin p) = b) : Solves w.net x := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact (pair x _ _).mpr ((eq _).trans (eq _).symm)

theorem legal_rows {B : Box} {h t u : ℕ} (ht : 0 < t) (le : t ≤ u)
    (eq : w.width = t) (room : ∀ i < w.len, Room B t u (w.ray.atPos i))
    (pins : ∀ q, (w.pin q).pix = q ∧ (w.pin q).cap = t ∧ (w.pin q).rank = h) :
    ∀ e ∈ w.net, Legal B h t e := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  apply legal ht le eq (room i (mem_range.mp hi)) (by simp [row])
  intro p hp
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · obtain ⟨a,b,c⟩ := pins (w.ray.atPos i)
    exact ⟨by rw [a]; exact Pixel.near_self _ _,b.ge,b.trans_le le,c.le⟩
  · obtain ⟨a,b,c⟩ := pins (w.ray.atPos (i+1))
    exact ⟨by rw [a]; exact w.ray.near i,b.ge,b.trans_le le,c.le⟩

end Track
end ArrowTime.Layout
