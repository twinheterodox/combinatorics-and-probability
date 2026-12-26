module
public import ArrowTime.Ladder
@[expose] public section

/-! The root sizes have bounded multiplicative gaps. Inserting one
more level raises the base exponent by at most H+32. Its first H bits
of slack are available by raising individual branching factors. -/
noncomputable section
open Finset
namespace ArrowTime.Ladder

theorem jump (H : ℕ) : base (H+1) (H+1) ≤ base H H + H + 32 := by
  have e : base (H+1) H ≤ base H H + H := by
    calc
      _ ≤ ∑ i ∈ range H, ((32+depth H (i+1))+1) := by
        apply sum_le_sum
        intro i _
        unfold depth
        omega
      _ = _ := by simp [sum_add_distrib,base]
  rw [base_next]
  have d : depth (H+1) (H+1) = 0 := by simp [depth]
  omega

theorem choose_exponent (x : ℕ) : ∃ H j, exponent H j H ≤ x ∧ x < exponent H j H + 32 := by
  have ex : ∃ H, x < base H H := by
    have b := large (x+1) 0 (x+1)
    unfold exponent at b
    exact ⟨x+1,by omega⟩
  let n := Nat.find ex
  have gt : x < base n n := Nat.find_spec ex
  have nz : n ≠ 0 := by
    intro e
    rw [e] at gt
    simp [base] at gt
  let H := n-1
  have lo : base H H ≤ x := le_of_not_gt (Nat.find_min ex (show H < n by unfold H; omega))
  have hi : x < base H H + H + 32 := by
    have e : H+1 = n := by unfold H; omega
    exact gt.trans_le (by simpa only [e] using jump H)
  refine ⟨H,x-base H H,?_⟩
  unfold exponent
  omega

theorem choose_scale {x : ℕ} (pos : 0 < x) :
    ∃ H j, scale H j H ≤ x ∧ x < 2^32 * scale H j H := by
  obtain ⟨H,j,le,lt⟩ := choose_exponent (Nat.log 2 x)
  refine ⟨H,j,(Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) le).trans
    (Nat.pow_log_le_self _ pos.ne'),?_⟩
  unfold scale
  rw [← pow_add]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))

def share (H i : ℕ) := (weight H i : ℝ)⁻¹
def total (H h : ℕ) := ∑ i ∈ range (h+1), share H i

theorem share_pos (H h : ℕ) : 0 < share H h := by unfold share weight; positivity

theorem total_succ (H h : ℕ) :
    total H (h+1) = total H h + share H (h+1) := sum_range_succ _ _

theorem total_zero (H : ℕ) : total H 0 = 1 := by
  simp [total,share,weight,depth]

theorem total_bound {H h : ℕ} (le : h ≤ H) : total H h ≤ 4 := by
  let f := fun i : ℕ => ((2:ℝ)^i)⁻¹
  have part (n : ℕ) : ∑ i ∈ range n, f i = 2 - 2*f n := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [sum_range_succ,ih]
      simp only [f,pow_succ,mul_inv_rev]
      ring
  have rev : ∑ i ∈ range (H+1), f (H-i) = ∑ i ∈ range (H+1), f i := by
    apply sum_bij' (fun i _ => H-i) (fun i _ => H-i)
    all_goals intro i hi; have le := mem_range.mp hi
    all_goals first | rfl | exact mem_range.mpr (by omega) | omega
  calc
    _ ≤ total H H := sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.succ_le_succ le)) (fun i _ _ => (share_pos _ i).le)
    _ ≤ ∑ i ∈ range (H+1), (f i + f (H-i)) := by
      apply sum_le_sum
      intro i _
      have p (j : ℕ) : 0 ≤ f j := by unfold f; positivity
      simp only [share,weight,Nat.cast_pow,Nat.cast_ofNat,depth]
      rcases le_total i (H-i) with u|v
      · rw [min_eq_left u]; exact le_add_of_nonneg_right (p _)
      · rw [min_eq_right v]; exact le_add_of_nonneg_left (p _)
    _ ≤ _ := by
      rw [sum_add_distrib,rev,part]
      have : 0 ≤ f (H+1) := by unfold f; positivity
      linarith

end ArrowTime.Ladder
