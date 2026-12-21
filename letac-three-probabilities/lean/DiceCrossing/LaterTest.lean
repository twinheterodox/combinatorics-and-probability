module

public import DiceCrossing.LaterFit

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

namespace Later

def second (e : Row) : Bool :=
  decide (e.i=0 ∧ e.j≤1 ∧ e.r=1 ∧ e.y=0 ∧ e.k=1 ∧ e.l=0 ∧ e.g=0 ∧ e.z=0)
def third (e : Row) (Y : ℕ) (s : Row) : Bool :=
  decide (s.r≤1 ∧ s.y=Y ∧ s.k=e.j ∧ s.l=1 ∧ s.g=0 ∧ s.z=0)
def fourth (e s w : Row) : Bool :=
  decide (w.k=s.i+s.j ∧ w.l=e.j+s.r ∧ w.g=s.y ∧ w.z=0)

set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

theorem checked : (Row.pool.filter second).all (fun e =>
    (Row.pool.filter (third e 1)).all fun s =>
      (Row.pool.filter (fourth e s)).all (drop e s)) = true := by
  decide +kernel

end Later
end DiceCrossing
