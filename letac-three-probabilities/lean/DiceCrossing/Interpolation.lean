module

public import DiceCrossing.SignedCubic

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

namespace Interpolation
variable {a : ℝ} {t : Tri} {H : ℤ → ℤ}

def signs (n : ℤ) := if 0 < n then (1:ℤ) else -1

def choices (n z : ℤ) :=
  (((List.range z.natAbs).map (fun (j : ℕ) => (j:ℤ)+1)).filter
    (fun x => decide (x ∣ z))).map (fun x => signs n*x - n^3)

def Fits (t : Tri) (H : ℤ → ℤ) := ∀ n, t.cubic n ∣ H n

theorem possible (h : Law a t) (d : Fits t H) (n : ℤ) (e : H n ≠ 0) :
    t.cubic n - n^3 ∈ choices n (H n) := by
  have s := h.sign n
  have ne : t.cubic n ≠ 0 := by split at s <;> omega
  have he : (t.cubic n).natAbs ≤ (H n).natAbs := Int.natAbs_le_of_dvd_ne_zero (d n) e
  have eq : ((t.cubic n).natAbs:ℤ) = signs n*t.cubic n := by
    unfold signs
    split <;> split at s <;> simp <;> omega
  apply List.mem_map.mpr
  refine ⟨((t.cubic n).natAbs:ℤ),List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(t.cubic n).natAbs-1,List.mem_range.mpr (show (t.cubic n).natAbs-1 < (H n).natAbs by omega),?_⟩,
    decide_eq_true ?_⟩,?_⟩
  · omega
  · rw [eq]
    unfold signs
    split <;> simpa using d n
  rw [eq]
  unfold signs
  split <;> simp

def restore (i j k u v w : ℤ) : Tri :=
  let x := (v-u)/(j-i)
  let y := (w-u)/(k-i)
  let m := (y-x)/(k-j)
  let l := x - m*(i+j)
  ⟨u-i*(l+i*m),l,m⟩

theorem recover (t : Tri) {i j k : ℤ} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    restore i j k (t.cubic i-i^3) (t.cubic j-j^3) (t.cubic k-k^3) = t := by
  have slope (u v : ℤ) (h : u ≠ v) :
      (t.cubic v-v^3-(t.cubic u-u^3))/(v-u) = t.l+t.m*(u+v) := by
    rw [show t.cubic v-v^3-(t.cubic u-u^3)=(v-u)*(t.l+t.m*(u+v)) by unfold Tri.cubic; ring,
      Int.mul_ediv_cancel_left _ (sub_ne_zero.mpr h.symm)]
  have e : (t.l+t.m*(i+k)-(t.l+t.m*(i+j)))/(k-j)=t.m := by
    rw [show t.l+t.m*(i+k)-(t.l+t.m*(i+j))=(k-j)*t.m by ring,
      Int.mul_ediv_cancel_left _ (sub_ne_zero.mpr c.symm)]
  simp only [restore,slope i j a,slope i k b,e,add_sub_cancel_right]
  congr 1
  unfold Tri.cubic
  ring
end Interpolation
end DiceCrossing
