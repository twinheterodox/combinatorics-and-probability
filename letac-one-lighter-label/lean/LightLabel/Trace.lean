module

public import LightLabel.Compare

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

/-- If the intermediate coefficients are all zero or all one, the final
coefficient would be a nonzero integer strictly between -1 and 1. -/
theorem differs (z : ℤ) (hz : z=0 ∨ z=1) :
    ∃ k : ℕ, k+1 < D.d ∧ D.e (k+1) ≠ z ∧ ∀ i < k, D.e (i+1) = z := by
  have hd := D.two_le
  suffices he : ∃ k : ℕ, k+1 < D.d ∧ D.e (k+1) ≠ z by
    refine ⟨Nat.find he,(Nat.find_spec he).1,(Nat.find_spec he).2,?_⟩
    intro i hi
    have := (Nat.find_spec he).1
    exact by_contra fun h ↦ Nat.find_min he hi ⟨by omega,h⟩
  by_contra! h
  have aux (n : ℕ) (hn : n < D.d) :
      D.q n ≠ 0 ∧ -1 ≤ D.q n ∧ D.q n ≤ 1 ∧ (z = 1 → 0 < D.q n) := by
    induction n with
    | zero => simp [q]
    | succ n ih =>
      obtain ⟨hne,hlo,hhi,hp⟩ := ih (by omega)
      rw [q,h _ hn]
      have ha := D.wt.1
      have hb := D.wt.2
      rcases hz with rfl|rfl
      · rw [Int.cast_zero,zero_sub]
        exact ⟨neg_ne_zero.mpr (mul_ne_zero ha.ne' hne),by nlinarith,by nlinarith,by simp⟩
      · have ht := hp rfl
        rw [Int.cast_one]
        have := mul_pos ha ht
        refine ⟨?_,?_,?_,?_⟩ <;> intros <;> nlinarith
  obtain ⟨hne,hlo,hhi,_⟩ := aux (D.d-1) (by omega)
  have he : (D.e D.d:ℝ) = D.a*D.q (D.d-1) := by
    have hh : D.q (D.d-1+1) = 0 := by rw [Nat.sub_add_cancel (by omega),D.q_end]
    rw [q,Nat.sub_add_cancel (by omega)] at hh
    exact sub_eq_zero.mp hh
  have ha := D.wt.1
  have hb := D.wt.2
  have hlo' : (-1:ℝ) < D.e D.d := by rw [he]; nlinarith
  have hhi' : (D.e D.d:ℝ) < 1 := by rw [he]; nlinarith
  norm_cast at hlo' hhi'
  rw [show D.e D.d = 0 by omega,Int.cast_zero] at he
  exact mul_ne_zero ha.ne' hne he.symm

theorem trace (ht : D.t < D.s) : D.e 1 = 1 := by
  obtain ⟨k,hk,hn,he⟩ := D.differs 0 (.inl rfl)
  obtain ⟨h₀,h₁⟩ := D.comparison (l:=1) (a:=fun j ↦ D.e (j+1)) (k:=k)
    (by omega) ht he (by omega)
  have hc := D.ones hk D.zero
  rw [add_zero] at hc
  rw [← D.change_first,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    D.c_at,hc] at h₀
  have ha : D.e (k+1) = 1 := by
    have := D.J_binary (↑(k+1)*D.t)
    omega
  rw [← D.change_first,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    D.c_at,D.ones hk D.r_mem,ha,one_mul] at h₁
  have := D.J_binary (↑(k+1)*D.t+D.r)
  have := D.J_binary (D.r-↑(k+1)*D.delta)
  have hz : k=0 := by omega
  simpa [hz] using ha

theorem three_le (ht : D.t < D.s) : 3 ≤ D.d := by
  obtain ⟨k,hk,hn,_⟩ := D.differs 1 (.inr rfl)
  have : k ≠ 0 := by rintro rfl; exact hn (D.trace ht)
  omega

end Table

end LightLabel
