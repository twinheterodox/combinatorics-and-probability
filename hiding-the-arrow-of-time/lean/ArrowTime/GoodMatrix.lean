module
public import ArrowTime.RandomMatrix
@[expose] public section

/-! Simultaneous distance guarantees for a tile, by counting all violations
over all matrices. The sum is strictly smaller than the number of matrices. -/

open Finset
namespace ArrowTime.Code

variable {I J : Type} [Fintype I] [Fintype J]

structure Good (A : I → Option J → Bit) : Prop where
  distance : ∀ u, u ≠ 0 → ¬ light (linear A u)
  orthogonal : ∀ v, v ≠ 0 → dual A v = 0 → ¬ light v

variable [DecidableEq I] [DecidableEq J]

def primalCost (A : I → Option J → Bit) : ℕ :=
  ∑ u : Option J → Bit, if u = 0 then 0 else if light (linear A u) then 1 else 0

def dualCost (A : I → Option J → Bit) : ℕ :=
  ∑ v : I → Bit, if v = 0 then 0 else if light v then (if dual A v = 0 then 1 else 0) else 0

theorem primal_total (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :
    (∑ A : I → Option J → Bit, primalCost A) * 2^Fintype.card I ≤
      2^(Fintype.card J + 1) * (Fintype.card (I → Option J → Bit) * volume I) := by
  unfold primalCost
  rw [sum_comm, sum_mul]
  calc
    _ ≤ ∑ _ : Option J → Bit, Fintype.card (I → Option J → Bit) * volume I := by
      apply sum_le_sum
      intro u _
      by_cases h : u = 0
      · simp [h]
      · simp only [ite_eq_right h]
        exact (linear_count h).le
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul, Fintype.card_fun, ZMod.card,
                      Fintype.card_option]

theorem dual_total (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :
    (∑ A : I → Option J → Bit, dualCost A) * 2^Fintype.card J ≤
      Fintype.card (I → Option J → Bit) * volume I := by
  unfold dualCost volume
  rw [sum_comm, sum_mul, mul_sum]
  apply sum_le_sum
  intro v _
  by_cases hv : v = 0
  · simp [hv]
  by_cases hl : light v
  · simp only [ite_eq_right hv, ite_eq_left hl, mul_one]
    exact (dual_count hv).le
  · simp [hl]

theorem total_lt (hd : Fintype.card J = Fintype.card I / 2) (big : 16 < Fintype.card I) :
    (∑ A : I → Option J → Bit, (primalCost A + dualCost A)) < Fintype.card (I → Option J → Bit) := by
  let n := Fintype.card (I → Option J → Bit)
  let m := Fintype.card I
  let d := Fintype.card J
  have hpow : (2 : ℕ)^(d+1) * 2^d ≤ 2 * 2^m := by
    rw [← pow_add, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by unfold d m; omega)
  have h : (∑ A : I → Option J → Bit, primalCost A) * 2^d ≤ 2 * (n * volume I) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2 : ℕ)^m)
    calc
      _ = ((∑ A : I → Option J → Bit, primalCost A) * 2^m) * 2^d := by ring
      _ ≤ 2^(d+1) * (n * volume I) * 2^d := Nat.mul_le_mul_right _ (primal_total I J)
      _ = 2^(d+1) * 2^d * (n * volume I) := by ring
      _ ≤ 2 * 2^m * (n * volume I) := Nat.mul_le_mul_right _ hpow
      _ = _ := by ring
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (2 : ℕ)^d)
  rw [sum_add_distrib,add_mul]
  calc
    _ ≤ 2 * (n * volume I) + n * volume I := Nat.add_le_add h (dual_total I J)
    _ = n * (3 * volume I) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (by unfold d; rw [hd]; exact volume_small I big)
      Fintype.card_pos

theorem good_of_zero {A : I → Option J → Bit} (h : primalCost A + dualCost A = 0) : Good A := by
  obtain ⟨hp,hd⟩ := Nat.add_eq_zero_iff.mp h
  unfold primalCost at hp
  unfold dualCost at hd
  constructor
  · intro u hu hl
    have g := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hp u (mem_univ _)
    simp [hu, hl] at g
  · intro v hv h0 hl
    have g := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hd v (mem_univ _)
    simp [hv,h0,hl] at g

theorem good_matrix (hd : Fintype.card J = Fintype.card I / 2) (big : 16 < Fintype.card I) :
    ∃ A : I → Option J → Bit, Good A := by
  by_contra! h
  apply (total_lt hd big).not_ge
  calc
    _ = ∑ _ : I → Option J → Bit, (1 : ℕ) := by simp
    _ ≤ _ := sum_le_sum fun A _ => Nat.one_le_iff_ne_zero.mpr (fun e => h A (good_of_zero e))

end ArrowTime.Code
