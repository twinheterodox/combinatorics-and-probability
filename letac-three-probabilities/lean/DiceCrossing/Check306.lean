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

theorem doneCheck306 : invalid middleTest ⟨⟨-1,1,0⟩,1,⟨1,-1,1⟩,⟨0,0,1⟩⟩ := by
  exact ⟨[Cross.scoreOf (fun x => if x=7 then -1 else 0)
      (fun x y => if x=1 ∧ y=5 then -1 else if x=1 ∧ y=8 then 1 else if x=4 ∧ y=4 then -1 else if x=4 ∧ y=6 then 1 else if x=4 ∧ y=7 then 1 else 0)], by decide +kernel⟩
end Layout

end DiceCrossing
