module

public import Mathlib.Tactic.IntervalCases
public import TilingBoxes.Levels
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
namespace TilingBoxes
open Finset
variable {a b c d : ℕ}

def Thin (a b c : ℕ) := ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → level a b c (p^j) ≤ 1

theorem by_valuations {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → m.factorization p ≤ n.factorization p) : m ≤ n := by
  apply Nat.le_of_dvd hn
  apply (Nat.factorization_le_iff_dvd hm.ne' hn.ne').mp
  intro p
  by_cases hp : p.Prime
  · exact h p hp
  rw [Nat.factorization_eq_zero_of_not_prime m hp]
  exact Nat.zero_le _

theorem carry_two (hd : 0 < d) (hc : d ≤ b%d+c%d) (ht : level 2 b c d ≤ 1) :
    d ∣ (b+1)*(c+1) := by
  have step (m : ℕ) (he : m%d+1 = d) : d ∣ m+1 :=
    ⟨m/d+1,by have := Nat.mod_add_div m d;rw [mul_add,mul_one];omega⟩
  by_cases hb : b%d+1 = d
  · exact dvd_mul_of_dvd_left (step _ hb) _
  by_cases hz : c%d+1 = d
  · exact dvd_mul_of_dvd_right (step _ hz) _
  have h₁ := Nat.mod_lt b hd
  have h₂ := Nat.mod_lt c hd
  have h : 2 ≤ level 2 b c d := by
    simp only [level,Nat.mod_eq_of_lt (show 2 < d by omega),le_min_iff]
    omega
  omega

theorem small_binomial (h : Thin 2 b c) : (c+b).choose b ≤ (b+1)*(c+1) := by
  apply by_valuations (Nat.choose_pos (by omega)) (by positivity)
  intro p hp
  let n := (b+1)*(c+1)
  let k := Nat.log p (c+b+n)+1
  have he : Nat.log p (c+b+n) < k := Nat.lt_succ_self _
  have ht := Nat.lt_pow_of_log_lt hp.one_lt he
  rw [Nat.factorization_choose' hp (b := k)
    ((Nat.log_mono_right (show c+b ≤ c+b+n by omega)).trans_lt he),
    Nat.factorization_eq_card_pow_dvd_of_lt (b := k) hp (show 0 < n by unfold n;positivity) (by omega)]
  apply card_le_card
  intro i hi
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,carry_two (pow_pos hp.pos _) hc (h p hp i (mem_Ico.mp hi).1)⟩

theorem choose_grow (hb : 2 ≤ b) (hc : (b+1)*(c+1) < (c+b).choose b) :
    (b+1)*(c+1+1) < (c+1+b).choose b := by
  have h := Nat.choose_mul_succ_eq (c+b) b
  rw [show c+b+1 = c+1+b by omega,show c+1+b-b = c+1 by omega] at h
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (c+1))
  rw [← h]
  exact lt_of_le_of_lt (by nlinarith [Nat.mul_le_mul_left ((b+1)*(c+1)) (show c+1+1 ≤ c+1+b by omega)] : (b+1)*(c+1+1)*(c+1) ≤ (b+1)*(c+1)*(c+1+b))
    (Nat.mul_lt_mul_of_pos_right hc (by omega))

theorem choose_more (hb : 3 ≤ b) (hc : 3 ≤ c) : (b+1)*(c+1) < (c+b).choose b := by
  induction c, hc using Nat.le_induction with
  | base =>
    rw [mul_comm,← Nat.choose_symm_add,add_comm 3 b]
    induction b, hb using Nat.le_induction with
    | base => decide
    | succ _ _ ih => exact choose_grow (by decide) ih
  | succ _ _ ih => exact choose_grow (by omega) ih

theorem thin_two (hb : 2 ≤ b) (hc : b ≤ c) (h : Thin 2 b c) : b = 2 ∧ c = 4 := by
  have hu := small_binomial h
  have he : b = 2 := by
    by_contra hh
    exact (choose_more (by omega) (by omega)).not_ge hu
  subst b
  have ht : c ≤ 4 := by
    by_contra! hg
    have he : (2+1)*(c+1) < (c+2).choose 2 := by
      clear h hc hu
      induction c, hg using Nat.le_induction with
      | base => decide
      | succ _ _ ih => exact choose_grow (by decide) ih
    omega
  interval_cases c
  · exact False.elim (by have := h 2 Nat.prime_two 2 (by decide); revert this;decide)
  · exact False.elim (by have := h 5 (by decide) 1 (by decide); revert this;decide)
  · exact ⟨rfl,rfl⟩

end TilingBoxes
