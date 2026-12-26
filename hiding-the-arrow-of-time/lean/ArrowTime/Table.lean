module
public import ArrowTime.Seats
@[expose] public section

/-! A rectangular crossing pattern for a binary matrix. Each check is a
vertical sum, with its optional output port at the top. A horizontal wire
from each child passes every check column once. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout

structure Table (k : ℕ) (J K : Type) where
  A : Matrix J K Bit
  f : Fin k ↪ J
  h : ℕ
  t : ℕ
  u : ℕ
  col : J → ℕ
  top : ℕ
  slot : K ↪ ℕ
  depth : ℕ
  lt : ∀ i, slot i < depth

namespace Table
variable {J K : Type} {k : ℕ} [Encodable J] [Encodable K] (a : Table k J K)

abbrev Key (k : ℕ) (J K : Type) := Fin k ⊕ K ⊕ (J × ℕ)

def port (i : Fin k) := fresh (I := Key k J K) (a.h+1) (.inl i)
  ⟨a.col (a.f i),a.top⟩ a.u
def wire (i : K) (p : Pixel) := fresh (I := Key k J K) (a.h+1) (.inr (.inl i)) p a.t
def shaft (j : J) : Ray := ⟨true,⟨a.col j,a.top⟩⟩
def carry (j : J) (i : ℕ) := fresh (I := Key k J K) (a.h+1) (.inr (.inr (j,i)))
  ((a.shaft j).atPos i) a.t
def level (i : K) := a.top + (a.slot i+1)
def cross (j : J) (i : K) : Pixel := ⟨a.col j,a.level i⟩
def tap (j : J) (i : K) :=
  if a.A j i = 0 then [] else [a.wire i (a.cross j i)]
def headPins (j : J) := seats a.f (fun i => [a.port i]) j
def scan (j : J) : Scan :=
  ⟨a.shaft j,0,a.t,a.depth,prepend (a.headPins j) (seats a.slot (a.tap j)),a.carry j,0⟩

def input (x : State) (i : Fin k) := x (a.port i)

theorem head_eq (j : J) (x : State) :
    valList x (a.headPins j) = Bank.pad a.f (a.input x) j := by
  by_cases e : ∃ i, a.f i = j
  · obtain ⟨i,rfl⟩ := e
    rw [Bank.pad_read,headPins,occupied]
    simp [valList,input]
  · rw [headPins,vacant _ _ j e,Bank.pad,Function.extend_apply' _ _ _ e]
    rfl

theorem tap_eq (j : J) (i : K) (x : State) :
    valList x (a.tap j i) = a.A j i * x (a.wire i (a.cross j i)) := by
  by_cases e : a.A j i = 0
  · simp [tap,e,valList]
  · simp [tap,bit_one _ e,valList]

theorem same_signal {x y : State} (tip : a.input y = a.input x)
    (w : ∀ i p, y (a.wire i p) = x (a.wire i p)) (j : J) (n : ℕ) :
    (a.scan j).signal y n = (a.scan j).signal x n := by
  cases n with
  | zero =>
    change valList y (a.headPins j) = valList x (a.headPins j)
    rw [head_eq,head_eq,tip]
  | succ n =>
    change valList y (seats a.slot (a.tap j) n) = valList x _
    apply seat_cases (P := fun _ l => valList y l = valList x l)
    · intro; rfl
    · intro i; rw [tap_eq,tap_eq,w]

variable [Fintype K]

theorem total (x : State) (v : K → Bit) (j : J)
    (eq : ∀ i, x (a.wire i (a.cross j i)) = v i) :
    (a.scan j).partialSum x (a.depth+1) =
      Bank.pad a.f (a.input x) j + a.A.mulVec v j := by
  change (a.scan j).partialSum x ((a.scan j).last+1) = _
  rw [(a.scan j).sum_eq (l := a.headPins j) (w := a.tap j) rfl a.lt,head_eq]
  simp only [tap_eq,eq,Matrix.mulVec,dotProduct]

theorem force (x : State) (v : K → Bit)
    (eq : ∀ j i, x (a.wire i (a.cross j i)) = v i)
    (ok : ∀ j, Solves (a.scan j).net x) :
    a.A.mulVec v = Bank.pad a.f (a.input x) := by
  funext j
  have z : (a.scan j).partialSum x (a.depth+1) = 0 := (a.scan j).force (ok j)
  rw [a.total x v j (eq j)] at z
  exact add_left_cancel (z.trans (bit_dbl _).symm)

def assign (x : State) (u : Bank.Word k) (v : K → Bit) (c : J → ℕ → Bit) :=
  write (a.h+1) (I := Key k J K) (Sum.elim u (Sum.elim v (Function.uncurry c))) x

omit [Fintype K] in
theorem assign_port (x : State) (u : Bank.Word k) (v : K → Bit) (c : J → ℕ → Bit) :
    a.input (a.assign x u v c) = u := by
  funext i; simp [assign,input,port]

omit [Fintype K] in
theorem assign_wire (x : State) (u : Bank.Word k) (v : K → Bit) (c : J → ℕ → Bit)
    (i : K) (p : Pixel) : a.assign x u v c (a.wire i p) = v i := by
  simp [assign,wire]

theorem extend (x : State) (u : Bank.Word k) (v : K → Bit)
    (eq : a.A.mulVec v = Bank.pad a.f u) :
    ∃ y, a.input y = u ∧ (∀ i p, y (a.wire i p) = v i) ∧
      (∀ j, Solves (a.scan j).net y) ∧ ∀ p : Pin, p.rank ≤ a.h → y p = x p := by
  let z := a.assign x u v 0
  let c := fun j => (a.scan j).partialSum z
  let y := a.assign x u v c
  refine ⟨y,a.assign_port _ _ _ _,a.assign_wire _ _ _ _,?_,
    fun p le => read_lower _ _ _ _ (Nat.lt_succ_of_le le)⟩
  intro j
  apply (a.scan j).extend_from (x := z)
  · change (a.scan j).partialSum z (a.depth+1) = 0
    rw [a.total z v j (fun i => a.assign_wire _ _ _ _ _ _),eq,show a.input z = u from
      a.assign_port _ _ _ _,bit_dbl]
  · exact a.same_signal ((a.assign_port _ _ _ _).trans (a.assign_port _ _ _ _).symm)
      (fun i p => (a.assign_wire _ _ _ _ i p).trans (a.assign_wire _ _ _ _ i p).symm) j
  · intro i _ _
    change y (a.carry j i) = 0 + c j i
    simp [y,carry,assign]

end Table
end ArrowTime.Layout
