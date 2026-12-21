module

public import DiceCrossing.LetacValues.Half
public import DiceCrossing.LetacValues.Incoming

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {a b : ℝ} {B : Die} {S : Finset ℤ}

theorem no_ratio (ha : 0 < a ∧ a < 1) (hi : IsIntegral ℤ a)
    (n k : ℕ) (hk : 0 < k) (he : (n:ℝ)*a=k) : False := by
  have hn : (n:ℝ) ≠ 0 := by
    intro h
    rw [h,zero_mul] at he
    exact (by exact_mod_cast hk : (0:ℝ)<k).ne he
  apply not_fraction hi ha.1 ha.2 ((k:ℚ)/n)
  push_cast
  exact (eq_div_iff hn).mpr ((mul_comm _ _).trans he)

theorem only_one_kind (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (hab : a+b=1) (hne : a ≠ b) (all : ∀ i ∈ S, B.weight i = a ∨ B.weight i = b)
    (he : a*a + ∑ i ∈ S, B.weight i = 1) :
    ∀ i ∈ S, B.weight i = a := by
  have positive (j) (hj : j ∈ S) : 0 < B.weight j := by
    rcases all j hj with h|h
    · exact h.symm ▸ ha.1
    · exact h.symm ▸ hb.1
  intro i hi
  rcases all i hi with h|h
  · exact h
  exfalso
  have pure (j) (hj : j ∈ S) : B.weight j = b := by
    rcases all j hj with e|e
    · have hn : i ≠ j := by
        intro eq
        subst j
        exact hne (e.symm.trans h)
      have hs := sum_le_sum_of_subset_of_nonneg
        (insert_subset hi (singleton_subset_iff.mpr hj))
        (fun z hz _ ↦ (positive z hz).le)
      rw [sum_pair hn,h,e] at hs
      nlinarith
    · exact e
  have eq : ∑ i ∈ S, B.weight i = (S.card:ℝ)*b := by
    rw [sum_congr rfl pure,sum_const,nsmul_eq_mul]
  have hc : (S.card:ℝ)=1+a := by
    apply mul_right_cancel₀ hb.1.ne'
    rw [← eq]
    nlinarith
  have h₁ : (1:ℝ) < S.card := by linarith [ha.1]
  have h₂ : (S.card:ℝ) < 2 := by linarith [ha.2]
  have : 1 < S.card := by exact_mod_cast h₁
  have : S.card < 2 := by exact_mod_cast h₂
  omega

end Letac
