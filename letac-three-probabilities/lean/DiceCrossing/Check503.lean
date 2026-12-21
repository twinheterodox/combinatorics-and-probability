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

theorem doneCheck503 : invalid lastTest ⟨⟨-1,3,-2⟩,1,⟨1,-1,1⟩,⟨-1,2,-2⟩⟩ := by
  exact ⟨[], by decide +kernel⟩
end Layout

end DiceCrossing
