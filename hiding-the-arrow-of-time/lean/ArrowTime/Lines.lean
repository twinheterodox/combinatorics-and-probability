module
public import ArrowTime.DrawMovie
@[expose] public section

/-! Local equations in the layout. A pin names a variable and specifies
a location and the maximum number of levels at which it can be read.
The name distinguishes wires at a crossing. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout

structure Pin where
  pix : Pixel
  cap : ℕ
  name : ℕ
  deriving DecidableEq

abbrev State := Pin → Bit

def parity : List Pin → Finset Pin
  | [] => ∅
  | p::l => if p ∈ parity l then (parity l).erase p else insert p (parity l)

theorem parity_sub {p : Pin} {l : List Pin} (h : p ∈ parity l) : p ∈ l := by
  induction l with
  | nil => exact False.elim (notMem_empty p h)
  | cons q l ih =>
    rw [parity] at h
    split at h
    · exact List.mem_cons.mpr (.inr (ih (mem_erase.mp h).2))
    · exact List.mem_cons.mpr ((mem_insert.mp h).imp_right ih)

theorem parity_card (l : List Pin) : (parity l).card ≤ l.length := by
  induction l with
  | nil => simp [parity]
  | cons p l ih =>
    rw [parity,List.length_cons]
    split
    · exact (card_le_card (erase_subset _ _)).trans (by omega)
    · rename_i h; rw [card_insert_of_notMem h]; omega

theorem parity_sum (x : State) (l : List Pin) :
    ∑ i ∈ parity l, x i = (l.map x).sum := by
  induction l with
  | nil => simp [parity]
  | cons p l ih =>
    rw [parity,List.map_cons,List.sum_cons,← ih]
    split
    · rename_i h
      rw [← add_sum_erase _ x h,← add_assoc,bit_dbl,zero_add]
    · rename_i h; rw [sum_insert h]

abbrev Layer := Fin 8

structure Line where
  pix : Pixel
  lane : Layer
  width : ℕ
  pins : List Pin
  label : Bit := 0
  deriving DecidableEq

abbrev Net := Finset Line

def Line.eval (e : Line) (x : State) := e.label + (e.pins.map x).sum

def Line.Valid (e : Line) : Prop :=
  0 < e.width ∧ e.pins.length ≤ 3 ∧
  ∀ p ∈ e.pins, e.pix.Near p.pix 1 ∧ e.width ≤ p.cap

def Occupies (e : Line) (q : Pixel) := ∃ j < e.width, q = e.pix.move j

def Clear (S : Net) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, e.lane = f.lane → ∀ q, Occupies e q → Occupies f q → e = f

structure Good (S : Net) : Prop where
  valid : ∀ e ∈ S, e.Valid
  clear : Clear S

variable {S : Net}

def Good.draw (h : Good S) : Drawing ↥S Pin 8 where
  vars e := parity e.val.pins
  width e := e.val.width
  pos e := (h.valid _ e.property).1
  three e := (parity_card _).trans (h.valid _ e.property).2.1
  pix e := e.val.pix
  lane e := e.val.lane
  local_vars e f v he hf :=
    ((h.valid _ e.property).2.2 v (parity_sub he)).1.trans
      ((h.valid _ f.property).2.2 v (parity_sub hf)).1.symm
  free := by
    intro e f i j hi hj eq lane
    have same := h.clear _ e.property _ f.property lane _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
    change e.val.pix.move i = f.val.pix.move j at eq
    rw [same] at eq
    exact ⟨Subtype.ext same,Nat.add_left_cancel (congrArg Pixel.x eq)⟩

def offset (S : Net) (c : Bool) (e : ↥S) : Bit := if c then e.val.label else 0

variable [Nonempty ↥S]

theorem Good.row (h : Good S) (e : ↥S) (x : State) :
    h.draw.system.row (Drawing.bump (offset S)) x e = e.val.eval x := by
  change (e.val.label + 0) + ∑ p ∈ parity e.val.pins, x p = _
  rw [add_zero,parity_sum]
  rfl

def Hides (S : Net) (m : ℕ) : Prop :=
  ∀ T ⊆ S, T.card < m → ∃ x : State, ∀ e ∈ T, e.eval x = 0

theorem Good.hidden (h : Good S) {m : ℕ} (hide : Hides S m) :
    h.draw.Hidden (offset S) m := by
  intro T ht
  have le : T.image Subtype.val ⊆ S := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact i.property
  obtain ⟨x,hx⟩ := hide _ le (card_image_le.trans_lt ht)
  exact ⟨x,fun e he => (h.row e x).trans (hx _ (mem_image_of_mem _ he))⟩

end ArrowTime.Layout
