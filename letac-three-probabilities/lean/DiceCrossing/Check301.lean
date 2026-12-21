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

theorem doneCheck301 : invalid middleTest ⟨⟨-1,1,0⟩,1,⟨0,0,1⟩,⟨0,-1,2⟩⟩ := by
  exact ⟨[Cross.scoreOf (fun x => if x=8 then -1 else 0)
      (fun x y => if x=2 ∧ y=6 then 1 else if x=2 ∧ y=8 then 1 else if x=5 ∧ y=6 then 1 else if x=6 ∧ y=8 then 1 else 0),
    Cross.scoreOf (fun x => if x=2 then -1 else if x=5 then -1 else if x=6 then -1 else if x=7 then -2 else if x=8 then -1 else 0)
      (fun x y => if x=1 ∧ y=1 then -1 else if x=1 ∧ y=6 then 1 else if x=1 ∧ y=7 then 1 else if x=1 ∧ y=8 then 2 else if x=2 ∧ y=4 then 1 else if x=2 ∧ y=8 then 2 else if x=3 ∧ y=5 then 1 else if x=3 ∧ y=7 then 1 else if x=4 ∧ y=4 then -1 else if x=4 ∧ y=6 then 2 else if x=4 ∧ y=7 then 1 else if x=5 ∧ y=7 then 1 else 0)], by decide +kernel⟩
end Layout

end DiceCrossing
