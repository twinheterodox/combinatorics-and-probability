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

theorem doneCheck105 : invalid firstTest ⟨⟨-1,3,-2⟩,-1,⟨1,-2,1⟩,⟨-1,1,-1⟩⟩ := by
  exact ⟨[Cross.scoreOf (fun x => if x=5 then -1 else if x=8 then -4 else 0)
      (fun x y => if x=2 ∧ y=4 then 1 else if x=2 ∧ y=6 then 4 else if x=2 ∧ y=7 then 4 else if x=3 ∧ y=3 then -1 else if x=3 ∧ y=5 then 1 else if x=4 ∧ y=6 then -1 else if x=4 ∧ y=8 then 1 else 0)], by decide +kernel⟩
end Layout

end DiceCrossing
