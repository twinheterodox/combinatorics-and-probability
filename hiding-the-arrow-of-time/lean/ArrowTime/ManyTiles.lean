module
public import ArrowTime.Tile
public import ArrowTime.Moment
public import ArrowTime.Split
@[expose] public section

/-! A simultaneous error requires many flips on the union of the selected
tiles. Projecting to that union gives the estimate independently of all
clean bits, including the unused part of the frame. -/

noncomputable section
open Finset Real
namespace ArrowTime.Code
variable {B I J P : Type} [Fintype B] [Fintype I] [Fintype J] [Fintype P]

theorem dist_rows (x y : B × I → Bool) :
    hammingDist x y = ∑ b, hammingDist (fun i => x (b,i)) (fun i => y (b,i)) := by
  simp only [hammingDist, card_filter, Fintype.sum_prod_type]

variable [DecidableEq J] (A : I → Option J → Bit)

def allWrong (u : B → Option J → Bit) (y : B × I → Bool) : Prop :=
  ∀ b, decode A (fun i => y (b,i)) none ≠ u b none

omit [Fintype B] in
theorem wrong_distance (h : Good A) {u : Option J → Bit} {y : I → Bool}
    (wrong : decode A y none ≠ u none) :
    Fintype.card I ≤ 32 * hammingDist (word A u) y := by
  exact le_of_not_gt fun few => wrong (congrFun (correct A h few) none)

theorem allWrong_distance (h : Good A) {u : B → Option J → Bit}
    {x y : B × I → Bool} (clean : ∀ b i, x (b,i) = word A (u b) i) (bad : allWrong A u y) :
    Fintype.card (B × I) ≤ 32 * hammingDist x y := by
  rw [dist_rows, mul_sum, Fintype.card_prod]
  calc
    _ = ∑ _ : B, Fintype.card I := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro b _
      simp only [clean]
      exact wrong_distance A h (bad b)

open scoped Classical in
theorem simultaneous [DecidableEq P] [DecidableEq I] [DecidableEq B]
    (h : Good A) (e : B × I ↪ P) (u : B → Option J → Bit)
    (x : P → Bool) (clean : ∀ b i, x (e (b,i)) = word A (u b) i) :
    (∑ y : P → Bool, if allWrong A u (y ∘ e) then noiseLaw x y else 0) ≤
      exp (-(tileRate * Fintype.card I)) ^ Fintype.card B := by
  have eq := noise_projection e x (fun z => if allWrong A u z then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at eq
  rw [eq, ← exp_nat_mul]
  refine (flip_tail (x ∘ e) (allWrong A u) (fun _ hy => allWrong_distance A h clean hy)).trans ?_
  rw [Fintype.card_prod,Nat.cast_mul]
  exact le_of_eq (congrArg exp (by ring))

end ArrowTime.Code
