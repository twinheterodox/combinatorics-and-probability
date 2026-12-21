module

public import DiceCrossing.Letac.CountGap

@[expose] public section
noncomputable section
namespace Letac.Counts
open Finset

theorem natural {L R : Finset ℤ} (z : ℤ) :
    tally L R 1 z = ((((L ×ˢ R).filter fun t ↦ t.1+t.2=z).card : ℕ) : ℝ) := by
  unfold tally
  simp only [one_mul]
  rw [← sum_product' L R (fun x y ↦ if x+y=z then (1:ℝ) else 0)]
  exact sum_boole _ _

theorem thin {L R : Finset ℤ} (h : distinctTotals L R) (z : ℤ) :
    tally L R 1 z = 0 ∨ tally L R 1 z = 1 := by
  let S := (L ×ˢ R).filter fun t ↦ t.1+t.2=z
  have hs : S.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro p q hp hq
    exact h (mem_filter.mp hp).1 (mem_filter.mp hq).1 ((mem_filter.mp hp).2.trans
      (mem_filter.mp hq).2.symm)
  rw [natural]
  change (S.card : ℝ) = 0 ∨ (S.card : ℝ) = 1
  rcases (show S.card = 0 ∨ S.card = 1 by omega) with he|he <;> simp [he]

theorem pattern {a b m : ℝ} {l : ℕ}
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hab : a+b = 1)
    (hl : 2 ≤ l) (he : a*b+l*b=1) (hm : m = 0 ∨ m = 1)
    (n p q : ℕ)
    (h : q + b*(n : ℝ) + (a*p+a*b*m) = 1) :
    Pattern l m n p q := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h₀ : 0 ≤ m := hm.elim (by intro e;rw [e]) (by intro e;rw [e];exact zero_le_one)
  have hlb := mul_le_mul_of_nonneg_right hl' hb.1.le
  have ha' : 1 < 2*a := by nlinarith [mul_pos ha.1 hb.1]
  have pn : (0:ℝ) ≤ p := Nat.cast_nonneg _
  have nn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have qn : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have v := mul_nonneg hb.1.le nn
  have w := mul_nonneg ha.1.le pn
  have u := mul_nonneg (mul_pos ha.1 hb.1).le h₀
  have pc : p ≤ 1 := by
    by_contra! hp
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    nlinarith [mul_le_mul_of_nonneg_left hp' ha.1.le]
  by_cases hq : q = 0
  · subst q
    rcases (show p = 0 ∨ p = 1 by omega) with rfl|rfl <;> rcases hm with rfl|rfl <;> norm_num at h
    · rcases le_or_gt n l with hv|hv
      · have hn : (n:ℝ) ≤ l := by exact_mod_cast hv
        nlinarith [mul_pos ha.1 hb.1,mul_le_mul_of_nonneg_left hn hb.1.le]
      · have hn : (l:ℝ)+1 ≤ n := by exact_mod_cast (show l+1 ≤ n by omega)
        nlinarith [mul_lt_of_lt_one_left hb.1 ha.2,mul_le_mul_of_nonneg_left hn hb.1.le]
    · have hn : (n:ℝ) = l := mul_left_cancel₀ hb.1.ne' (by nlinarith)
      rw [hn]
      constructor <;> norm_num; ring
    · have hn : (n:ℝ) = 1 := mul_left_cancel₀ hb.1.ne' (by nlinarith)
      rw [hn]
      constructor <;> norm_num
    · by_cases hn : n = 0
      · subst n
        norm_num at h
        nlinarith [mul_lt_of_lt_one_left hb.1 ha.2]
      · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith [mul_pos ha.1 hb.1,mul_le_mul_of_nonneg_left hn' hb.1.le]
  · have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have hn : (n:ℝ) = 0 := (mul_eq_zero.mp (show b*(n:ℝ)=0 by linarith)).resolve_left hb.1.ne'
    have hp : (p:ℝ) = 0 := (mul_eq_zero.mp (show a*(p:ℝ)=0 by linarith)).resolve_left ha.1.ne'
    have ht : m = 0 := (mul_eq_zero.mp (show a*b*m=0 by linarith)).resolve_left (mul_pos ha.1 hb.1).ne'
    have hs : (q:ℝ) = 1 := by linarith
    rw [hn,hp,ht,hs]
    constructor <;> norm_num

end Letac.Counts
