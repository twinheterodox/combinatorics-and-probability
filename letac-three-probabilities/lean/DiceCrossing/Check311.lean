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

theorem doneCheck311 : invalid middleTest ⟨⟨-1,2,-1⟩,1,⟨0,0,1⟩,⟨1,-2,2⟩⟩ := by
  exact ⟨[Cross.scoreOf (fun x => if x=8 then -1 else 0)
      (fun x y => if x=2 ∧ y=6 then 1 else if x=2 ∧ y=8 then 1 else if x=5 ∧ y=6 then 1 else if x=6 ∧ y=8 then 1 else 0)], by decide +kernel⟩
end Layout

end DiceCrossing
