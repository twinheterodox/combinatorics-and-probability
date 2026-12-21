module

public import DiceCrossing.ReadMid0
public import DiceCrossing.ReadMid1
public import DiceCrossing.ReadMid2
public import DiceCrossing.ReadMid3
public import DiceCrossing.ReadMid4

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

namespace Layout

theorem part {α : Type} (xs : List α) (f : α → Bool) (i : ℕ) (hi : i < xs.length)
    (h : ((xs.drop i).take 1).all f = true) : f xs[i] = true := by
  apply List.all_eq_true.mp h
  have lt : 0 < ((xs.drop i).take 1).length := by simp; omega
  simpa using List.getElem_mem (l:=((xs.drop i).take 1)) lt

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem united : (Row.pool.filter solo).all (fun e =>
    (Row.pool.filter between).all (coverMiddle e)) = true := by
  have len : (Row.pool.filter solo).length = 5 := by decide +kernel
  apply List.all_eq_true.mpr
  intro e h
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
  apply part _ (fun e => (Row.pool.filter between).all (coverMiddle e)) i hi
  have b : i < 5 := hi.trans_eq len
  interval_cases i
  · exact readMid0
  · exact readMid1
  · exact readMid2
  · exact readMid3
  · exact readMid4

end Layout
end DiceCrossing
