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

theorem doneCheck100 : invalid firstTest ⟨⟨-1,0,2⟩,1,⟨-1,1,1⟩,⟨2,-2,-1⟩⟩ := by
  exact ⟨[Cross.scoreOf (fun x => if x=4 then -5 else if x=5 then -3 else if x=7 then -17 else if x=8 then -9 else 0)
      (fun x y => if x=1 ∧ y=1 then -7 else if x=1 ∧ y=2 then -3 else if x=1 ∧ y=5 then 5 else if x=1 ∧ y=6 then 11 else if x=1 ∧ y=7 then 4 else if x=2 ∧ y=2 then -5 else if x=2 ∧ y=3 then -4 else if x=2 ∧ y=4 then 3 else if x=2 ∧ y=5 then 3 else if x=2 ∧ y=6 then 9 else if x=2 ∧ y=7 then 7 else if x=4 ∧ y=6 then 17 else if x=4 ∧ y=7 then 11 else if x=4 ∧ y=8 then 13 else if x=5 ∧ y=6 then 9 else if x=5 ∧ y=7 then 5 else 0)], by decide +kernel⟩
end Layout

end DiceCrossing
