module
public import ArrowTime.Witness
@[expose] public section

/-! Estimate the number of binary vectors of weight at most M/16.
All counts, including the eighth-power comparison, are natural numbers. -/

open Finset
namespace ArrowTime.Code
variable {I : Type} [Fintype I]

def wt (v : I → Bit) : ℕ := (univ.filter fun i => v i ≠ 0).card

def light (v : I → Bit) : Prop := 16 * wt v ≤ Fintype.card I

instance (v : I → Bit) : Decidable (light v) := inferInstanceAs (Decidable (16 * wt v ≤ _))

def score (b : Bit) : ℕ := if b = 0 then 16 else 1

theorem score_total : ∑ b : Bit, score b = 17 := by decide

theorem score_product (v : I → Bit) :
    ∏ i, score (v i) = 16^(Fintype.card I - wt v) := by
  have e : (univ.filter fun i => v i = 0).card + wt v = Fintype.card I := by
    simpa only [wt, ne_eq, card_univ] using
      card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => v i = 0)
  unfold score
  rw [← prod_filter, prod_const]
  congr 1
  omega

variable [DecidableEq I]

def volume (I : Type) [Fintype I] [DecidableEq I] : ℕ :=
  ∑ v : I → Bit, if light v then 1 else 0

theorem score_sum (I : Type) [Fintype I] [DecidableEq I] :
    ∑ v : I → Bit, ∏ i, score (v i) = 17^Fintype.card I := by
  rw [← Fintype.prod_sum (κ := fun _ : I => Bit) (fun _ b => score b)]
  simp only [score_total,prod_const,card_univ]

theorem volume_weighted (I : Type) [Fintype I] [DecidableEq I] :
    volume I * 16^(Fintype.card I - Fintype.card I / 16) ≤ 17^Fintype.card I := by
  rw [volume, sum_mul, ← score_sum I]
  apply sum_le_sum
  intro v _
  rw [score_product]
  split
  next h =>
    rw [one_mul]
    unfold light at h
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  next => simp

theorem volume_small (I : Type) [Fintype I] [DecidableEq I] (big : 16 < Fintype.card I) :
    3 * volume I < 2^(Fintype.card I / 2) := by
  let M := Fintype.card I
  let b := M - M / 16
  have lt : (volume I * 16^b)^8 < (2^33)^M := by
    calc
      _ ≤ (17^M)^8 := Nat.pow_le_pow_left (volume_weighted I) _
      _ = (17^8)^M := by rw [← pow_mul,← pow_mul,Nat.mul_comm M]
      _ < _ := Nat.pow_lt_pow_left (by norm_num) (by unfold M; omega)
  have hpow : (volume I)^8 * 2^(4*b*8) < 2^(33*M) := by
    rw [mul_pow, show (16 : ℕ) = 2^4 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul] at lt
    simpa only [Nat.mul_assoc] using lt
  have cmp : (3 * volume I)^8 < (2^(M/2))^8 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (2 : ℕ)^(4*b*8))
    calc
      _ = 3^8 * ((volume I)^8 * 2^(4*b*8)) := by rw [mul_pow, mul_assoc]
      _ < 3^8 * 2^(33*M) := Nat.mul_lt_mul_of_pos_left hpow (by norm_num)
      _ ≤ 2^13 * 2^(33*M) := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ (2^(M/2))^8 * 2^(4*b*8) := by
        rw [← pow_add, ← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by unfold b M; omega)
  exact lt_of_not_ge fun h => cmp.not_ge (Nat.pow_le_pow_left h _)

end ArrowTime.Code
