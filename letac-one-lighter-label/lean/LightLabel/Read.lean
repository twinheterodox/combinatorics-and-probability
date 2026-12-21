module

public import LightLabel.Basis

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

open Letac.Columns
namespace Table
variable (D : Table)

def read (p : ℕ → ℤ) := ∑ j ∈ range D.d, (p j:ℝ)*D.q j

def scalar (z : ℤ) (j : ℕ) : ℤ := if j=0 then z else 0

theorem read_scalar (z : ℤ) : D.read (scalar z) = z := by
  have := D.two_le
  rw [read,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [scalar,q]
  · intro j _ hn
    simp [scalar,hn]

theorem read_sub (p v : ℕ → ℤ) : D.read (p-v) = D.read p - D.read v := by
  simp [read,sub_mul,sum_sub_distrib]

theorem read_sum {ι : Type} (s : Finset ι) (p : ι → ℕ → ℤ) :
    D.read (∑ i ∈ s, p i) = ∑ i ∈ s, D.read (p i) := by
  simp only [read]
  rw [sum_comm (s:=s)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_apply,Int.cast_sum,sum_mul]

theorem read_zero_aux (p : ℕ → ℤ) (n : ℕ) (hn : n ≤ D.d)
    (h : ∑ j ∈ range n, (p j:ℝ)*D.q j = 0) : ∀ j < n, p j = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ] at h
    have hc : Column D.a n 0 (∑ j ∈ range n, (p j:ℝ)*D.q j) := by
      have aux (s : Finset ℕ) (hs : s ⊆ range n) :
          Column D.a n 0 (∑ j ∈ s, (p j:ℝ)*D.q j) := by
        induction s using Finset.induction_on with
        | empty =>
          rw [sum_empty]
          exact Below.zero.column
        | @insert i s hi step =>
          rw [sum_insert hi]
          have hh := (D.q_column i (-p i)).raise_degree
            (mem_range.mp (hs (mem_insert_self ..)))
          have he := (step (fun _ hm ↦ hs (mem_insert_of_mem hm))).sub hh
          simpa [neg_mul,add_comm] using he
      exact aux _ Subset.rfl
    rw [eq_neg_of_add_eq_zero_left h] at hc
    have ht := D.q_column n (-p n)
    rw [Int.cast_neg,neg_mul] at ht
    have hz := Column.unique D.integral (by rw [D.deg]; omega) ht hc
    have he := neg_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by simp))
    rw [he,Int.cast_zero,zero_mul,add_zero] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt|rfl
    · exact ih (by omega) h j hlt
    · exact he

theorem unique {p v : ℕ → ℤ} (h : D.read p = D.read v) :
    ∀ j < D.d, p j = v j := by
  have eq : D.read (p-v) = 0 := by rw [read_sub,h,sub_self]
  exact fun j hj ↦ sub_eq_zero.mp (D.read_zero_aux _ _ le_rfl eq j hj)

def sigma (p : ℕ → ℤ) := ∑ j ∈ range D.d, D.e (j+1) * p j

def act (p : ℕ → ℤ) : ℕ → ℤ
  | 0 => D.sigma p
  | j+1 => -p j

theorem read_act (p : ℕ → ℤ) : D.read (D.act p) = D.a*D.read p := by
  have he : (∑ j ∈ range (D.d+1), ((D.act p j):ℝ)*D.q j) =
      D.sigma p - ∑ j ∈ range D.d, (p j:ℝ)*D.q (j+1) := by
    rw [sum_range_succ']
    simp [act,show D.q 0 = 1 from rfl,neg_mul,sum_neg_distrib,sub_eq_add_neg,add_comm]
  rw [sum_range_succ,D.q_end,mul_zero,add_zero] at he
  rw [read,he,sigma,Int.cast_sum,← sum_sub_distrib,read,mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [q]
  push_cast
  ring

end Table

end LightLabel
