module
public import ArrowTime.Cells
public import ArrowTime.Bond
@[expose] public section

/-! Coordinates of one branching step. Column and row numbers may be
assigned in any order. A separate corridor runs above each child row. -/
noncomputable section
open Finset
namespace ArrowTime.Layout

def border (K J u : ℕ) := 32*u + 2*(K*u) + J*u
def side (n s g : ℕ) := n*(g+s) + g

structure Plan (n k l : ℕ) (J : Type) where
  o : Pixel
  h : ℕ
  s : ℕ
  t : ℕ
  u : ℕ
  ht : 0 < t
  le : t ≤ u
  A : Matrix J (Leads n l) Bit
  f : Fin k ↪ J

namespace Plan
variable {n k l : ℕ} {J : Type} [Fintype J] (z : Plan n k l J)

def D := Fintype.card (Leads n l) * z.u
def W := Fintype.card J * z.u
def cells : Cells n := ⟨z.o,z.s,border (Fintype.card (Leads n l)) (Fintype.card J) z.u⟩
def offset := 15*z.u + z.D
def startX := z.o.x + 10*z.u + z.D

omit [Fintype J] in
theorem pos : 0 < z.u := z.ht.trans_le z.le

theorem gap : z.cells.gap = 32*z.u + 2*z.D + z.W := rfl

def route (C : Grid n → Panel l) : Route k J (Leads n l) where
  A := z.A
  f := z.f
  h := z.h
  t := z.t
  u := z.u
  col j := z.startX + spread z.u j
  top := z.o.y+10*z.u
  slot := spaced z.pos
  depth := z.D
  lt i := lt_of_lt_of_le (Nat.lt_add_of_pos_right z.pos) (spread_lt z.u i)
  left i := z.o.x + 10*z.u + spread z.u i
  right := z.startX + z.W
  mid i := (z.cells.cell i.1).y + z.offset + spread z.u i
  tip i := (C i.1).port i.2

structure Ready (C : Grid n → Panel l) : Prop where
  boxes : ∀ i, (C i).box = z.cells.child i
  placed : ∀ i, Placed (C i) z.h z.t

variable {z} {C : Grid n → Panel l} (r : z.Ready C)

theorem ledge (z : Plan n k l J) (i : Leads n l) :
    z.o.x + 10*z.u ≤ (z.route C).left i ∧ (z.route C).left i + z.u ≤ z.startX := by
  have a : spread z.u i + z.u ≤ z.D := spread_lt _ _
  change _ ≤ z.o.x+10*z.u+spread z.u i ∧ z.o.x+10*z.u+spread z.u i+z.u ≤ _
  unfold startX
  omega

theorem column (z : Plan n k l J) (j : J) :
    z.startX ≤ (z.route C).col j ∧ (z.route C).col j + z.u ≤ z.startX+z.W := by
  have a : spread z.u j + z.u ≤ z.W := spread_lt _ _
  change _ ≤ z.startX+spread z.u j ∧ z.startX+spread z.u j+z.u ≤ _
  omega

theorem deck (z : Plan n k l J) (i : Leads n l) :
    z.cells.start z.o.y i.1.2 + (15*z.u+z.D) ≤ (z.route C).mid i ∧
    (z.route C).mid i + z.u ≤ z.cells.start z.o.y i.1.2 + z.cells.gap := by
  have a : spread z.u i + z.u ≤ z.D := spread_lt _ _
  rw [z.gap]
  change _ ≤ z.cells.start z.o.y i.1.2 + (15*z.u+z.D) + spread z.u i ∧
    z.cells.start z.o.y i.1.2 + (15*z.u+z.D) + spread z.u i + z.u ≤ _
  omega

include r
theorem foot (i : Leads n l) :
    let p := (z.route C).toe i
    z.cells.start z.o.x i.1.1 + z.cells.gap ≤ p.x ∧
    p.x + z.t ≤ z.cells.start z.o.x i.1.1 + z.cells.pitch ∧
    z.cells.start z.o.y i.1.2 + z.cells.gap ≤ p.y ∧
    p.y + z.t ≤ z.cells.start z.o.y i.1.2 + z.cells.pitch := by
  have ins := ((r.placed i.1).tip i.2).1
  have xx := (r.placed i.1).roomX i.2
  have yy := (r.placed i.1).roomY
  have eq := (r.placed i.1).row i.2
  rw [r.boxes] at ins xx yy eq
  simp only [Route.toe,route,Cells.child,Cells.base,Cells.cell,square,
    Pixel.move,Box.In,Cells.pitch,show z.cells.origin = z.o from rfl] at ins xx yy eq ⊢
  omega

theorem turns : (z.route C).Turns := by
  have pos := z.pos
  constructor
  · intro i j
    exact (Nat.le_add_right _ z.u).trans
      ((z.ledge (C := C) i).2.trans (z.column (C := C) j).1)
  · intro j
    exact (Nat.le_add_right _ z.u).trans (z.column (C := C) j).2
  · intro i
    have d := (z.deck (C := C) i).1
    have lo : z.o.y ≤ z.cells.start z.o.y i.1.2 := Nat.le_add_right _ _
    have a : spread z.u i + z.u ≤ z.D := spread_lt _ _
    change z.o.y + 10*z.u + (spread z.u i + 1) ≤ _
    omega
  · intro i
    have x := (foot r i).1
    have lo : z.o.x ≤ z.cells.start z.o.x i.1.1 := Nat.le_add_right _ _
    have l := (z.ledge (C := C) i).2
    rw [z.gap] at x
    unfold startX at l
    omega
  · intro i
    exact (Nat.le_add_right _ z.u).trans ((z.deck (C := C) i).2.trans (foot r i).2.2.1)

end Plan
end ArrowTime.Layout
