module

public import DiceCrossing.Check100
public import DiceCrossing.Check101
public import DiceCrossing.Check102
public import DiceCrossing.Check103
public import DiceCrossing.Check104
public import DiceCrossing.Check105
public import DiceCrossing.Check106
public import DiceCrossing.Check107
public import DiceCrossing.Check108
public import DiceCrossing.Check109
public import DiceCrossing.Check300
public import DiceCrossing.Check301
public import DiceCrossing.Check302
public import DiceCrossing.Check303
public import DiceCrossing.Check304
public import DiceCrossing.Check305
public import DiceCrossing.Check306
public import DiceCrossing.Check307
public import DiceCrossing.Check308
public import DiceCrossing.Check309
public import DiceCrossing.Check310
public import DiceCrossing.Check311
public import DiceCrossing.Check312
public import DiceCrossing.Check313
public import DiceCrossing.Check314
public import DiceCrossing.Check315
public import DiceCrossing.Check316
public import DiceCrossing.Check317
public import DiceCrossing.Check318
public import DiceCrossing.Check319
public import DiceCrossing.Check320
public import DiceCrossing.Check321
public import DiceCrossing.Check322
public import DiceCrossing.Check323
public import DiceCrossing.Check324
public import DiceCrossing.Check325
public import DiceCrossing.Check326
public import DiceCrossing.Check500
public import DiceCrossing.Check501
public import DiceCrossing.Check502
public import DiceCrossing.Check503
public import DiceCrossing.Check504
public import DiceCrossing.Check505
public import DiceCrossing.Check506
public import DiceCrossing.Check507
public import DiceCrossing.Check508
public import DiceCrossing.Check509
public import DiceCrossing.Check510
public import DiceCrossing.Check511
public import DiceCrossing.Check512
public import DiceCrossing.Check513

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

namespace Layout
theorem invalid1 : ∀ p ∈ deck1, invalid firstTest p := by
  apply byParts
  exact ⟨doneCheck100, doneCheck101, doneCheck102, doneCheck103, doneCheck104, doneCheck105, doneCheck106, doneCheck107, doneCheck108, doneCheck109⟩

theorem invalid3 : ∀ p ∈ deck3, invalid middleTest p := by
  apply byParts
  exact ⟨doneCheck300, doneCheck301, doneCheck302, doneCheck303, doneCheck304, doneCheck305, doneCheck306, doneCheck307, doneCheck308, doneCheck309, doneCheck310, doneCheck311, doneCheck312, doneCheck313, doneCheck314, doneCheck315, doneCheck316, doneCheck317, doneCheck318, doneCheck319, doneCheck320, doneCheck321, doneCheck322, doneCheck323, doneCheck324, doneCheck325, doneCheck326⟩

theorem invalid5 : ∀ p ∈ deck5, invalid lastTest p := by
  apply byParts
  exact ⟨doneCheck500, doneCheck501, doneCheck502, doneCheck503, doneCheck504, doneCheck505, doneCheck506, doneCheck507, doneCheck508, doneCheck509, doneCheck510, doneCheck511, doneCheck512, doneCheck513⟩
end Layout

end DiceCrossing
