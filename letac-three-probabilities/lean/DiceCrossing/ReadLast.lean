module

public import DiceCrossing.Deck

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

namespace Layout
set_option maxHeartbeats 35000000
set_option maxRecDepth 32768

theorem readLast : (Row.pool.filter Later.second).all (fun e =>
    (Row.pool.filter (Later.third e 0)).all (coverLast e)) = true := by
  decide +kernel
end Layout

end DiceCrossing
