module

public import DiceCrossing.Numerator

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

namespace Together

def initial (e : Row) : Bool :=
  decide (e.r=1 ∧ e.y=1 ∧ e.k=1 ∧ e.l=0 ∧ e.g=0 ∧ e.z=0)

def next (s : Row) : Bool := decide (s.l=1 ∧ s.g=1 ∧ s.z=0)
def shift (w : Row) : Bool :=
  decide (w.k=2 ∧ w.r+w.y=1 ∧ w.l=0 ∧ w.g=0 ∧ w.z=0)
def exactThird (s : Row) : Bool :=
  decide (s.k=0 ∧ s.l=1 ∧ s.g=1 ∧ s.z=0)
def fourth (s w : Row) : Bool :=
  decide (w.k=s.i+s.j ∧ w.l=s.r ∧ w.g=s.y ∧ w.z=1)

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

theorem shifts : (Row.pool.filter initial).all (fun e =>
    (Row.pool.filter next).all fun s =>
      (Row.pool.filter shift).all (excluded e s)) = true := by
  decide +kernel

def start : Row := ⟨0,0,1,1,1,0,0,0⟩
theorem aligned : (Row.pool.filter exactThird).all (fun s =>
    (Row.pool.filter (fourth s)).all (excluded start s)) = true := by
  decide +kernel

end Together
end DiceCrossing
