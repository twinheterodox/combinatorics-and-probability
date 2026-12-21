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

theorem doneCheck109 : invalid firstTest ⟨⟨-2,7,-5⟩,-1,⟨1,-4,1⟩,⟨-1,3,-1⟩⟩ := by
  exact ⟨[Cross.scoreOf (fun x => if x=4 then -5 else if x=5 then -17 else if x=7 then -3 else if x=8 then -9 else 0)
      (fun x y => if x=1 ∧ y=6 then -4 else if x=2 ∧ y=3 then 11 else if x=2 ∧ y=4 then 17 else if x=2 ∧ y=6 then 9 else if x=2 ∧ y=7 then 9 else if x=3 ∧ y=3 then -7 else if x=3 ∧ y=5 then 4 else if x=3 ∧ y=6 then -3 else if x=3 ∧ y=7 then 5 else if x=4 ∧ y=5 then 11 else if x=4 ∧ y=6 then 3 else if x=4 ∧ y=8 then 13 else if x=5 ∧ y=6 then 7 else if x=5 ∧ y=7 then 5 else if x=6 ∧ y=6 then -5 else if x=6 ∧ y=7 then 3 else 0)], by decide +kernel⟩
end Layout

end DiceCrossing
