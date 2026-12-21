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

theorem readMid4 : ((Row.pool.filter solo).drop 4 |>.take 1).all (fun e =>
    (Row.pool.filter between).all (coverMiddle e)) = true := by
  decide +kernel
end Layout

end DiceCrossing
