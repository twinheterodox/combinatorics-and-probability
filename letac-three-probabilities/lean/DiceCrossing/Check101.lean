module

public import DiceCrossing.Conditions

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

namespace Layout
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem doneCheck101 : invalid firstTest ⟨⟨-1,0,1⟩,-1,⟨-1,0,1⟩,⟨1,-1,-1⟩⟩ := by
  exact ⟨[], by decide +kernel⟩
end Layout

end DiceCrossing
