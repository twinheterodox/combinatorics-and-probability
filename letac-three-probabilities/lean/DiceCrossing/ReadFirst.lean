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

theorem readFirst : (Row.pool.filter early).all coverPair = true := by
  decide +kernel
end Layout

end DiceCrossing
