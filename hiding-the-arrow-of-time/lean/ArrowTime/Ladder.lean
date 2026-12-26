module
public import ArrowTime.Grow
@[expose] public section

/-! An integral choice of branching factors. The distance from the
nearer end controls both the redundancy and the width of the checks.
Using powers of two keeps all widths integral. -/
noncomputable section
open Finset
namespace ArrowTime.Ladder

def depth (H h : ℕ) := min h (H-h)
def base (H h : ℕ) := ∑ i ∈ range h, (32 + depth H (i+1))
def exponent (H j h : ℕ) := base H h + min h j
def step (H j h : ℕ) := 32 + depth H (h+1) + if h < j then 1 else 0

def scale (H j h : ℕ) := 2 ^ exponent H j h
def thick (H j h : ℕ) := 2 ^ (exponent H j h - 10*depth H h)
def splitN (H j h : ℕ) := 2 ^ step H j h
def bits (H h : ℕ) := 2*(36+depth H h)
def weight (H h : ℕ) := 2 ^ depth H h

variable (H j h : ℕ)

theorem neighbor : depth H h ≤ depth H (h+1)+1 ∧ depth H (h+1) ≤ depth H h+1 := by
  unfold depth
  omega

theorem base_next : base H (h+1) = base H h + (32+depth H (h+1)) := sum_range_succ _ _

theorem exponent_next : exponent H j (h+1) = step H j h + exponent H j h := by
  unfold exponent step
  rw [base_next]
  split <;> omega

theorem large : 32*h ≤ exponent H j h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [exponent_next]
    unfold step
    omega

theorem height : 32*depth H h ≤ exponent H j h :=
  (Nat.mul_le_mul_left 32 (min_le_left _ _)).trans (large _ _ _)

theorem scale_next : scale H j (h+1) = splitN H j h * scale H j h := by
  unfold scale splitN
  rw [exponent_next,pow_add]

theorem factor : thick H j h * weight H h ^ 10 = scale H j h := by
  have le := height H j h
  unfold thick weight scale
  rw [← pow_mul,← pow_add,show exponent H j h - 10*depth H h + depth H h*10 =
    exponent H j h by omega]

theorem square : scale H j h ≤ thick H j h ^ 2 := by
  have le := height H j h
  unfold scale thick
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem twice : weight H h ^ 2 ≤ thick H j h := by
  have le := height H j h
  unfold weight thick
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem increasing : thick H j h ≤ thick H j (h+1) := by
  have b := neighbor H h
  unfold thick
  rw [exponent_next]
  unfold step
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ratio : 2*thick H j (h+1) ≤ (2048*splitN H j h)*thick H j h := by
  have b := neighbor H h
  unfold thick splitN
  rw [exponent_next,show 2048 = (2:ℕ)^11 by decide,← pow_add,← pow_add,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem upper : thick H j (h+1) ≤ (2^44*weight H h)*thick H j h := by
  have b := neighbor H h
  unfold thick weight
  rw [exponent_next,← pow_add,← pow_add]
  unfold step
  exact Nat.pow_le_pow_right (by decide) (by split <;> omega)

theorem branch :
    2^32*weight H (h+1) ≤ splitN H j h ∧ splitN H j h ≤ 2^33*weight H (h+1) := by
  unfold weight splitN step
  rw [← pow_add,← pow_add]
  constructor <;> apply Nat.pow_le_pow_right (by decide) <;> split <;> omega

theorem enough : splitN H j h * splitN H j h ≤ 2^bits H h := by
  have b := neighbor H h
  unfold splitN bits step
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by split <;> omega)

theorem ports : bits H (h+1) ≤ 2*bits H h := by
  have b := neighbor H h
  unfold bits
  omega

theorem bits_le : bits H h ≤ 256*weight H (h+1) := by
  have b := neighbor H h
  have p : depth H (h+1) < weight H (h+1) := Nat.lt_two_pow_self
  unfold bits
  omega

theorem start : scale H j 0 = 1 ∧ thick H j 0 = 1 := by
  simp [scale,thick,exponent,base,depth]

theorem end_eq : thick H j H = scale H j H := by simp [scale,thick,depth]

end ArrowTime.Ladder
