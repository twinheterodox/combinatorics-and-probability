module

public import TilingBoxes.Floors
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset

/-- The hyperfactorial in the cleared MacMahon product. -/
def qB (n : ℕ) : ℤ[X] := ∏ i ∈ range n, ∏ j ∈ range i, (X^(j+1)-1)

/-- Candidate factorization of the box volume polynomial. -/
def volume (a b c : ℕ) : ℤ[X] :=
  ∏ d ∈ Icc 1 (a+b+c), cyclotomic d ℤ ^ level a b c d

theorem qfact_eq {n N : ℕ} (h : n ≤ N) :
    (∏ j ∈ range n, (X^(j+1)-1:ℤ[X])) =
      ∏ d ∈ Icc 1 N, cyclotomic d ℤ ^ (n/d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,ih (by omega)]
    have he : {d ∈ Icc 1 N | d ∣ n+1} = (n+1).divisors := by
      ext d
      simp only [mem_filter,mem_Icc,Nat.mem_divisors]
      constructor
      · exact fun h ↦ ⟨h.2,by omega⟩
      · exact fun h' ↦ ⟨⟨Nat.pos_of_dvd_of_pos h'.1 (by omega),
          (Nat.le_of_dvd (by omega) h'.1).trans h⟩,h'.1⟩
    rw [← prod_cyclotomic_eq_X_pow_sub_one (Nat.succ_pos n) ℤ,← he,prod_filter,← prod_mul_distrib]
    apply prod_congr rfl
    intro d _
    rw [Nat.succ_div,pow_add]
    split <;> simp

theorem qB_eq {n N : ℕ} (h : n ≤ N) :
    qB n = ∏ d ∈ Icc 1 N, cyclotomic d ℤ ^ H d n := by
  unfold qB
  rw [prod_congr rfl (fun i hi ↦ qfact_eq ((mem_range.mp hi).le.trans h)),prod_comm]
  simp only [H,Finset.prod_pow_eq_pow_sum]

theorem macmahon (a b c : ℕ) :
    volume a b c * (qB (a+b) * qB (a+c) * qB (b+c)) =
      qB (a+b+c) * qB a * qB b * qB c := by
  rw [volume,qB_eq (N := a+b+c) (by omega),qB_eq (N := a+b+c) (by omega),
    qB_eq (N := a+b+c) (by omega),qB_eq (N := a+b+c) (by omega),
    qB_eq (N := a+b+c) (by omega),qB_eq (N := a+b+c) (by omega),qB_eq (N := a+b+c) (by omega)]
  simp only [← prod_mul_distrib,← pow_add]
  apply prod_congr rfl
  intro d hd
  rw [floor_level (mem_Icc.mp hd).1]
  simp only [add_assoc]

end TilingBoxes
