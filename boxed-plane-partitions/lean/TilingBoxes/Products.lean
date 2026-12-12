module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import TilingBoxes.Lcm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace TilingBoxes
open Finset
open scoped Nat
variable {i a b c : ℕ}

def B (n : ℕ) := ∏ i ∈ range n, i !
theorem Bpos (n : ℕ) : 0 < B n := prod_pos fun _ _ ↦ Nat.factorial_pos _
theorem Bsucc (n : ℕ) : B (n+1) = B n * n ! := prod_range_succ _ _

/-- Interior of an (a+1) by (b+1) rectangle, with the first row and last column removed. -/
def top (a b c : ℕ) := B (a+b+c+1)*B (a+1)*B (b+1)*B (c+1)
def bottom (a b c : ℕ) := B (a+b+1)*B (a+c+1)*B (b+c+1)

theorem top_pos (a b c : ℕ) : 0 < top a b c :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Bpos _) (Bpos _)) (Bpos _)) (Bpos _)
theorem bottom_pos (a b c : ℕ) : 0 < bottom a b c :=
  Nat.mul_pos (Nat.mul_pos (Bpos _) (Bpos _)) (Bpos _)

def F (a b c : ℕ) : ℚ := (top a b c : ℚ) / bottom a b c

def row (i b c : ℕ) : ℚ := ∏ j ∈ range b, (1+(c:ℚ)/(i+j+1))

theorem row_succ (i b c : ℕ) : row i (b+1) c = row i b c * (1+(c:ℚ)/(i+b+1)) := by
  rw [row,prod_range_succ];rfl

theorem row_eq (i b c : ℕ) : row i b c =
    ((i+b+c)! : ℚ)*i ! / (((i+b)! : ℚ)*(i+c)!) := by
  induction b with
  | zero =>
    have hi : (i ! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
    have hc : ((i+c)! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    simp only [row,range_zero,prod_empty,Nat.add_zero]
    field_simp
  | succ b ih =>
    rw [row_succ,ih,show i+(b+1)+c = i+b+c+1 by omega,show i+(b+1) = i+b+1 by omega,
      Nat.factorial_succ,Nat.factorial_succ (i+b)]
    push_cast
    have hu : ((i+b)! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hv : ((i+c)! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
    ring

theorem Fstep (a b c : ℕ) : F (a+1) b c = F a b c * row (a+1) b c := by
  have ht : top (a+1) b c = top a b c * (((a+1)+b+c)! * (a+1)!) := by
    unfold top
    rw [show a+1+b+c+1 = a+b+c+1+1 by omega,Bsucc (a+b+c+1),
      Bsucc (a+1),show a+1+b+c = a+b+c+1 by omega]
    ring
  have hb : bottom (a+1) b c = bottom a b c * (((a+1)+b)! * ((a+1)+c)!) := by
    unfold bottom
    rw [show a+1+b+1 = a+b+1+1 by omega,show a+1+c+1 = a+c+1+1 by omega,
      Bsucc (a+b+1),Bsucc (a+c+1),show a+1+b = a+b+1 by omega,show a+1+c = a+c+1 by omega]
    ring
  rw [F,F,ht,hb,row_eq,div_mul_div_comm]
  push_cast
  rfl

theorem F_eq (a b c : ℕ) : F a b c = ∏ i ∈ range a, row (i+1) b c := by
  induction a with
  | zero =>
    have h : top 0 b c = bottom 0 b c := by
      simp only [top,bottom,Nat.zero_add,show B 1 = 1 by decide];ring
    have hz : (bottom 0 b c : ℚ) ≠ 0 := by exact_mod_cast (bottom_pos 0 b c).ne'
    rw [F,h,div_self hz,range_zero,prod_empty]
  | succ a ih => rw [Fstep,ih,prod_range_succ]

end TilingBoxes
