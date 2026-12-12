module

public import TilingBoxes.Floors
public import TilingBoxes.Products

@[expose] public section
namespace TilingBoxes
open Finset
variable {a b c d k n p : ℕ}

theorem Hsucc (d n : ℕ) : H d (n+1) = H d n+n/d := sum_range_succ _ _

theorem interior_floor (hd : 0 < d) (ht : level (a+1) (b+1) c d ≤ 1) :
    H d (a+b+c+1) + H d (a+1) + H d (b+1) + H d (c+1) ≤
      H d (a+b+1) + H d (a+c+1) + H d (b+c+1) + (if d ≤ a+b+1 then 1 else 0) := by
  have he := floor_level hd (a+1) (b+1) c
  rw [show a+1+(b+1)+c = a+b+c+1+1 by omega,show a+1+(b+1) = a+b+1+1 by omega,
    show a+1+c = a+c+1 by omega,show b+1+c = b+c+1 by omega,Hsucc d (a+b+c+1),
    Hsucc d (a+b+1),show (a+b+c+1)/d = (a+b+1+c)/d by rw [show a+b+c+1 = a+b+1+c by omega],
    Nat.add_div hd] at he
  rw [Hsucc d c]
  by_cases h : d ≤ a+b+1
  · rw [ite_eq_left h];omega
  rw [ite_eq_right h]
  by_cases hz : d ≤ (a+b+1)%d + c%d
  · rw [ite_eq_left hz] at he; omega
  rw [Nat.mod_eq_of_lt (by omega)] at hz
  have hh : level (a+1) (b+1) c d ≤ 0 := by
    simp only [level,min_le_iff]
    have ht₁ := Nat.mod_le (a+1) d
    have ht₂ := Nat.mod_le (b+1) d
    exact Or.inr (Or.inr (Or.inl (by omega)))
  omega

theorem Bval (hp : p.Prime) (hk : Nat.log p n < k) :
    (B n).factorization p = ∑ j ∈ Ico 1 k, H (p^j) n := by
  rw [B,Nat.factorization_prod (fun i _ ↦ (Nat.factorial_pos i).ne'),Finsupp.finsetSum_apply]
  unfold H
  rw [sum_comm (s := Ico 1 k)]
  apply sum_congr rfl
  intro i hi
  exact Nat.factorization_factorial hp ((Nat.log_mono_right (mem_range.mp hi).le).trans_lt hk)

theorem upper (h : Thin (a+1) (b+1) c) : F a b c ≤ L (a+b+1) := by
  have he : top a b c ≤ bottom a b c * L (a+b+1) := by
    apply by_valuations (top_pos _ _ _) (Nat.mul_pos (bottom_pos _ _ _) (Lpos _))
    intro p hp
    let k := Nat.log p (a+b+c+1)+1
    have hk (m : ℕ) (hm : m ≤ a+b+c+1) : Nat.log p m < k :=
      (Nat.log_mono_right hm).trans_lt (Nat.lt_succ_self _)
    rw [Nat.factorization_mul (bottom_pos _ _ _).ne' (Lpos _).ne',Finsupp.add_apply,top,bottom]
    simp only [Nat.factorization_mul (Nat.mul_pos (Nat.mul_pos (Bpos _) (Bpos _)) (Bpos _)).ne' (Bpos _).ne',
      Nat.factorization_mul (Nat.mul_pos (Bpos _) (Bpos _)).ne' (Bpos _).ne',
      Nat.factorization_mul (Bpos _).ne' (Bpos _).ne',Finsupp.add_apply]
    rw [Bval hp (hk (a+b+c+1) le_rfl), Bval hp (hk (a+1) (by omega)),
      Bval hp (hk (b+1) (by omega)), Bval hp (hk (c+1) (by omega)), Bval hp (hk (a+b+1) (by omega)),
      Bval hp (hk (a+c+1) (by omega)), Bval hp (hk (b+c+1) (by omega)),
      Lsum hp (by omega) (hk (a+b+1) (by omega))]
    simp only [← sum_add_distrib]
    exact sum_le_sum fun j hj ↦ interior_floor (pow_pos hp.pos _) (h p hp j (mem_Ico.mp hj).1)
  rw [F,div_le_iff₀ (by exact_mod_cast bottom_pos a b c),mul_comm]
  exact_mod_cast he

end TilingBoxes
