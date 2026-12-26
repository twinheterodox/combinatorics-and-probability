module
public import ArrowTime.Threshold
public import ArrowTime.DecoderBound
@[expose] public section

/-! Positions on a nonwrapping lattice. Bounded occupancy and distance
imply a uniform degree bound, including near the edge of the screen. -/
noncomputable section
open Finset
namespace ArrowTime
open Clusters

structure Pixel where
  x : ℕ
  y : ℕ
  deriving DecidableEq

namespace Pixel
variable {p q u : Pixel} {m n : ℕ}

def Near (p q : Pixel) (n : ℕ) :=
  p.x ≤ q.x+n ∧ q.x ≤ p.x+n ∧ p.y ≤ q.y+n ∧ q.y ≤ p.y+n

theorem Near.symm (h : Near p q n) : Near q p n := ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

theorem Near.trans (h : Near p q m) (g : Near q u n) : Near p u (m+n) := by
  unfold Near at *
  omega

theorem Near.mono (h : Near p q m) (le : m ≤ n) : Near p q n := by
  unfold Near at *
  omega

def move (p : Pixel) (j : ℕ) : Pixel := ⟨p.x+j,p.y+j⟩

theorem Near.move (h : Near p q m) {i j : ℕ} (a : i ≤ j+n) (b : j ≤ i+n) :
    Near (p.move i) (q.move j) (m+n) := by
  simp only [Near,Pixel.move] at *
  omega

theorem near_self (p : Pixel) (n : ℕ) : Near p p n := by unfold Near; omega

end Pixel

structure Box where
  corner : Pixel
  width : ℕ
  height : ℕ

def Box.In (B : Box) (p : Pixel) :=
  B.corner.x ≤ p.x ∧ p.x < B.corner.x+B.width ∧
  B.corner.y ≤ p.y ∧ p.y < B.corner.y+B.height

structure Canvas (P : Type) (lanes : ℕ) where
  pix : P → Pixel
  lane : P → Fin lanes
  unique : ∀ i j, pix i = pix j → lane i = lane j → i = j

namespace Canvas
open scoped Classical
variable {P : Type} {lanes : ℕ} (c : Canvas P lanes) [Fintype P]

def neighbors (i : P) : Finset P := univ.filter fun j => (c.pix i).Near (c.pix j) 4

theorem neighbor_iff (i j : P) :
    j ∈ c.neighbors i ↔ (c.pix i).Near (c.pix j) 4 := by simp [neighbors]

theorem symmetric : Sym c.neighbors :=
  fun i j h => (c.neighbor_iff j i).mpr ((c.neighbor_iff i j).mp h).symm

def region (B : Box) : Finset P := univ.filter fun i => B.In (c.pix i)

theorem capacity (B : Box) : (c.region B).card ≤ B.width * B.height * lanes := by
  have ok (i : ↥(c.region B)) : B.In (c.pix i) := (mem_filter.mp i.property).2
  let e : ↥(c.region B) → (Fin B.width × Fin B.height) × Fin lanes := fun i =>
    ((⟨(c.pix i).x - B.corner.x,by have := ok i; unfold Box.In at this; omega⟩,
      ⟨(c.pix i).y - B.corner.y,by have := ok i; unfold Box.In at this; omega⟩),c.lane i)
  have inj : Function.Injective e := by
    intro i j h
    obtain ⟨hp,hl⟩ := Prod.mk.inj h
    obtain ⟨hx,hy⟩ := Prod.mk.inj hp
    have xi := congrArg Fin.val hx
    have yi := congrArg Fin.val hy
    have hi := ok i
    have hj := ok j
    refine Subtype.ext (c.unique _ _ ?_ hl)
    change (c.pix i).x - B.corner.x = (c.pix j).x - B.corner.x at xi
    change (c.pix i).y - B.corner.y = (c.pix j).y - B.corner.y at yi
    have ex : (c.pix i).x = (c.pix j).x := by unfold Box.In at *; omega
    have ey : (c.pix i).y = (c.pix j).y := by unfold Box.In at *; omega
    exact (show ∀ p q : Pixel, p.x = q.x → p.y = q.y → p = q by
      rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl) _ _ ex ey
  simpa using Fintype.card_le_of_injective e inj

theorem degree (i : P) : (c.neighbors i).card ≤ 9 * 9 * lanes := by
  let B : Box := ⟨⟨(c.pix i).x-4,(c.pix i).y-4⟩,9,9⟩
  apply le_trans _ (c.capacity B)
  apply card_le_card
  intro j h
  have e := (c.neighbor_iff i j).mp h
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simp only [B,Box.In,Pixel.Near] at *
  omega

variable [DecidableEq P]

theorem radius (i : P) (n : ℕ) (j : P) (h : j ∈ ball c.neighbors i n) :
    (c.pix i).Near (c.pix j) (4*n) := by
  induction n generalizing j with
  | zero =>
    have e : j = i := mem_singleton.mp h
    rw [e]
    exact Pixel.near_self _ _
  | succ n ih =>
    rcases mem_union.mp h with h|h
    · exact (ih _ h).mono (by omega)
    obtain ⟨k,hk,hj⟩ := mem_biUnion.mp h
    rw [Nat.mul_succ]
    exact (ih k hk).trans ((c.neighbor_iff _ _).mp hj)

end Canvas
end ArrowTime
