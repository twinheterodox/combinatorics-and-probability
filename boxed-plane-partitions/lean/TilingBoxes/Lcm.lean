module

public import TilingBoxes.Two
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas

@[expose] public section
namespace TilingBoxes
open Finset
variable {p n k m : ℕ}

def L (n : ℕ) := (Icc 1 n).lcm id

theorem Lpos (n : ℕ) : 0 < L n := Nat.pos_of_ne_zero (by simp [L])

theorem Lval (hp : p.Prime) (hn : 0 < n) :
    (L n).factorization p = Nat.log p n := by
  apply le_antisymm
  · rw [L,Finset.factorization_lcm (fun i h ↦ show id i ≠ 0 from Nat.ne_of_gt (mem_Icc.mp h).1)]
    apply Finset.sup_le
    intro i hi
    obtain ⟨hi,he⟩ := mem_Icc.mp hi
    exact Nat.le_log_of_pow_le hp.one_lt
      ((Nat.le_of_dvd hi (Nat.ordProj_dvd i p)).trans he)
  apply (hp.pow_dvd_iff_le_factorization (Lpos n).ne').mp
  exact Finset.dvd_lcm (f := id) (b := p^(Nat.log p n))
    (mem_Icc.mpr ⟨pow_pos hp.pos _,Nat.pow_log_le_self _ hn.ne'⟩)

theorem Lsum (hp : p.Prime) (hn : 0 < n) (hk : Nat.log p n < k) :
    (L n).factorization p = ∑ j ∈ Ico 1 k, if p^j ≤ n then 1 else 0 := by
  rw [Lval hp hn,← sum_filter,sum_const,smul_eq_mul,mul_one]
  have he : {j ∈ Ico 1 k | p^j ≤ n} = Ico 1 (Nat.log p n+1) := by
    ext j
    simp only [mem_filter,mem_Ico,← Nat.le_log_iff_pow_le hp.one_lt hn.ne']
    omega
  rw [he,Nat.card_Ico];omega

def carry (m n d : ℕ) : ℕ := if d ≤ n%d+m%d then 1 else 0

theorem choose_sum (hp : p.Prime) (hk : Nat.log p (m+n) < k) :
    ((m+n).choose n).factorization p = ∑ j ∈ Ico 1 k, carry m n (p^j) := by
  rw [Nat.factorization_choose' hp hk]
  simp [carry]

theorem Lstep (hm : 0 < m) (hn : n ≤ m) :
    L (m+n) ≤ L m * (m+n).choose n := by
  have hc := Nat.choose_pos (show n ≤ m+n by omega)
  apply by_valuations (Lpos _) (Nat.mul_pos (Lpos m) hc)
  intro p hp
  let k := Nat.log p (m+n)+1
  have hk : Nat.log p (m+n) < k := Nat.lt_succ_self _
  rw [Nat.factorization_mul (Lpos m).ne' hc.ne', Finsupp.add_apply,
    Lsum hp (by omega) hk, Lsum hp hm ((Nat.log_mono_right (Nat.le_add_right m n)).trans_lt hk),
    choose_sum hp hk,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  unfold carry
  by_cases h : p^j ≤ m
  · split_ifs <;> omega
  rw [Nat.mod_eq_of_lt (show n < p^j by omega),Nat.mod_eq_of_lt (show m < p^j by omega)]
  split_ifs <;> omega

theorem Lbound (n : ℕ) (hn : 0 < n) : L n ≤ 4^(n-1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n = 1
    · subst n; decide
    let m := n - n/2
    let r := n/2
    have h : n = m+r := by unfold m r;omega
    have hr : 0 < r := by unfold r;omega
    have hm : r ≤ m := by unfold r m;omega
    have hc : (m+r).choose r ≤ 4^r := by
      calc
        _ ≤ 2^(m+r-1) := by
          have hu := Nat.choose_succ_le_two_pow (m+r-1) r
          rw [Nat.sub_add_cancel (by omega)] at hu
          exact hu
        _ ≤ (2:ℕ)^(2*r) := Nat.pow_le_pow_right (by decide) (by unfold m r;omega)
        _ = _ := by rw [pow_mul];rfl
    rw [h]
    apply (Lstep (by omega : 0 < m) hm).trans
    apply (Nat.mul_le_mul (ih m (by omega) (by omega)) hc).trans
    rw [← pow_add,show m-1+r = m+r-1 by omega]

end TilingBoxes
