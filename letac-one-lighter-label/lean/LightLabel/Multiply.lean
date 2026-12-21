module

public import LightLabel.Filter

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

open LaurentPolynomial

theorem clear_column {P W : Poly} (h : D.Slice P W) (n l : ℕ) (hl : l ≤ n+5) :
    Starts (D.Ux^(n+5-l)*D.column P W l-D.Ux^n*(D.X^3*P)) (l*D.t+1) := by
  induction l using (measure (fun l : ℕ => 5-l)).wf.induction with
  | h l ih =>
    by_cases hz : l < 5
    · have ht := D.tpos
      have hi := ih (l+1) (by change 5-(l+1)<5-l;omega) (by omega)
      have hn := ((D.advance h l hz).mul (D.U_low.pow (n+5-(l+1)))).add
        (hi.down (by push_cast;linarith))
      rw [show n+5-l=n+5-(l+1)+1 by omega,pow_succ]
      convert hn using 1
      ring
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hz)
    rw [add_comm 5 r,column,← mul_assoc,← pow_add,
      show n+5-(r+5)+r=n by omega,sub_self]
    simp [Starts]

def termN (y : ℤ) (i : ℕ) : Poly :=
  C (D.e i)*T (i*y)*D.Ux^(D.d-i)

theorem norm_sum (y : ℤ) :
    D.norm D.Ux y = ∑ i ∈ range (D.d+1), D.termN y i := by
  rw [sum_range_succ',norm,add_comm]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [termN,T_pow,show D.d-1-i=D.d-(i+1) by omega]
  · simp [termN,D.e_zero]

def staged (P W : Poly) (y : ℤ) (j i : ℕ) : Poly :=
  C (D.e i)*T (i*y)*D.column P W (j-i)

theorem each_stage {P W : Poly} (h : D.Slice P W) {y : ℤ} (hy : D.t ≤ y)
    {j i : ℕ} (hj : j ≤ D.d) (hi : i ≤ D.d) :
    Starts (D.staged P W y j i*D.Ux^(D.d+5-j)-D.termN y i*(D.X^3*P))
      (j*D.t+1) := by
  have ht := D.tpos
  by_cases he : i ≤ j
  · have hc := D.clear_column h (D.d-i) (j-i) (by omega)
    rw [show D.d-i+5-(j-i)=D.d+5-j by omega] at hc
    unfold staged termN
    rw [show C (D.e i)*T (i*y)*D.column P W (j-i)*D.Ux^(D.d+5-j)-
        C (D.e i)*T (i*y)*D.Ux^(D.d-i)*(D.X^3*P) =
        C (D.e i)*(T (i*y)*(D.Ux^(D.d+5-j)*D.column P W (j-i)-D.Ux^(D.d-i)*(D.X^3*P))) by ring]
    intro k hk
    rw [scale_coeff,shift_coeff,hc,mul_zero]
    rw [Nat.cast_sub he]
    nlinarith [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℤ) i)]
  · have hp : Low P := by
      intro i hi'
      have := h.agree i (by omega)
      simpa [(D.U_low.mul h.low) i hi'] using this
    have hx : Low D.X := by
      intro i hi'
      rw [X,front,pattern_coeff,ite_eq_right (fun hu => hi'.not_ge (D.first _ (mem_filter.mp hu).1))]
    rw [staged,show j-i=0 by omega,column,mul_one,termN,mul_assoc (C _*T _) (D.Ux^(D.d-i))]
    intro k hk
    have hk' : k-i*y < 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℤ) i),
        mul_lt_mul_of_pos_right (show (j:ℤ) < i by omega) ht]
    simp only [mul_assoc,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,scale_coeff,shift_coeff,
      D.U_low.pow _ _ hk',((D.U_low.pow _).mul ((hx.pow 3).mul hp)) _ hk',sub_self]
end Table
end LightLabel
