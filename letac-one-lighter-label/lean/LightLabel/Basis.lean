module

public import LightLabel.Reflect

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

open Polynomial Letac.Columns
namespace Table
variable (D : Table)

def d := (minpoly ℤ D.a).natDegree

theorem deg : (minpoly ℚ D.a).natDegree = D.d := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ D.integral,
    (minpoly.monic D.integral).natDegree_map]
  rfl

theorem two_le : 2 ≤ D.d := by
  apply (minpoly.two_le_natDegree_iff D.integral).mpr
  rintro ⟨z,hz⟩
  have ht : (z:ℝ) = D.a := by simpa using hz
  have h₀ : 0 < (z:ℝ) := ht.symm ▸ D.wt.1
  have h₁ : (z:ℝ) < 1 := ht.symm ▸ D.wt.2
  norm_cast at h₀ h₁
  omega

def e (j : ℕ) : ℤ := (-1)^j * (minpoly ℤ D.a).coeff (D.d-j)

theorem e_zero : D.e 0 = 1 := by
  simpa [e,d] using (minpoly.monic D.integral).coeff_natDegree

def q : ℕ → ℝ
  | 0 => 1
  | j+1 => (D.e (j+1):ℝ)-D.a*q j

theorem q_formula (j : ℕ) (hj : j ≤ D.d) :
    D.q j = (-1:ℝ)^j * ∑ i ∈ range (j+1),
      ((minpoly ℤ D.a).coeff (D.d-j+i) : ℝ) * D.a^i := by
  induction j with
  | zero =>
    simp [q,d,(minpoly.monic D.integral).coeff_natDegree]
  | succ j ih =>
    rw [q,ih (by omega),sum_range_succ' (fun i ↦
      ((minpoly ℤ D.a).coeff (D.d-(j+1)+i) : ℝ) * D.a^i) (j+1)]
    have h : (∑ i ∈ range (j+1),
        ((minpoly ℤ D.a).coeff (D.d-(j+1)+(i+1)) : ℝ) * D.a^(i+1)) =
        (∑ i ∈ range (j+1), ((minpoly ℤ D.a).coeff (D.d-j+i) : ℝ) * D.a^i)*D.a := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [show D.d-(j+1)+(i+1) = D.d-j+i by omega,pow_succ,mul_assoc]
    rw [h,e]
    push_cast
    simp only [Nat.add_zero,pow_succ,pow_zero]
    ring

theorem q_end : D.q D.d = 0 := by
  have h := minpoly.aeval ℤ D.a
  rw [aeval_eq_sum_range] at h
  simp only [zsmul_eq_mul] at h
  rw [D.q_formula _ le_rfl]
  simp only [Nat.sub_self,Nat.zero_add,d,h,mul_zero]

theorem q_column (j : ℕ) (z : ℤ) :
    Column D.a j ((-1)^j*z) ((z:ℝ)*D.q j) := by
  induction j with
  | zero => simpa [q] using Column.int (a:=D.a) z
  | succ j ih =>
    have h := ((Column.int (a:=D.a) (z*D.e (j+1))).raise_degree
      (Nat.zero_lt_succ j)).sub ih.shift
    rw [q,show (-1:ℤ)^(j+1)*z=0-(-1)^j*z by ring,
      show (z:ℝ)*((D.e (j+1):ℝ)-D.a*D.q j) =
        ((z*D.e (j+1):ℤ):ℝ) - D.a*((z:ℝ)*D.q j) by push_cast; ring]
    exact h

end Table

end LightLabel
