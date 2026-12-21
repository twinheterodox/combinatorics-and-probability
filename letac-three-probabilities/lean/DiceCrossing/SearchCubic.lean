module

public import DiceCrossing.Interpolation

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

namespace Interpolation
variable {a : ℝ} {t : Tri} {H : ℤ → ℤ}

def test (H : ℤ → ℤ) (t : Tri) : Bool :=
  [0,1,-1,2,-2,3,-3,4,-4,5].all fun i =>
    let v := t.cubic i
    (if i > 0 then decide (0 < v) else decide (v < 0)) && decide (v ∣ H i)

def check (H : ℤ → ℤ) (q : Tri → Bool) : Bool :=
  match [0,1,-1,2,-2,3,-3].filter (fun i => decide (H i ≠ 0)) with
  | i::j::k::_ =>
    decide (i ≠ j ∧ i ≠ k ∧ j ≠ k) &&
    (choices i (H i)).all fun u =>
      (choices j (H j)).all fun v =>
        (choices k (H k)).all fun w =>
          let c := restore i j k u v w
          !test H c || q c
  | _ => false

theorem correct (h : Law a t) (d : Fits t H) {q : Tri → Bool} (e : check H q = true) :
    q t = true := by
  have ht : test H t = true := by
    apply List.all_eq_true.mpr
    intro i _
    have hs := h.sign i
    simp only [Bool.and_eq_true,decide_eq_true_eq,and_iff_left (d i)]
    split <;> split at hs <;> simp_all
  unfold check at e
  split at e
  next i j k xs eq =>
    have ne (n) (hn : n ∈ i::j::k::xs) : H n ≠ 0 := by
      rw [←eq] at hn
      exact of_decide_eq_true (List.mem_filter.mp hn).2
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at e
    have E := e.2 _ (possible h d _ (ne i (by simp))) _ (possible h d _ (ne j (by simp)))
        _ (possible h d _ (ne k (by simp)))
    rwa [recover _ e.1.1 e.1.2.1 e.1.2.2,ht,Bool.not_true,Bool.false_or] at E
  contradiction
end Interpolation
end DiceCrossing
