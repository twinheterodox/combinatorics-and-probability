module
public import DiceCrossing.Second

@[expose] public section
noncomputable section
namespace DiceCrossing.Indicators
variable (s : Indicators)

theorem options :
    (s.d = ((s.H (2*s.f)-s.lam^2 : ℤ):ℚ)) ∨
    (s.d = ((2-s.lam^2 : ℤ):ℚ) ∧ s.err s.lam 1 (2*s.f) = 0) := by
  rw [s.second,err,sub_self,s.start.2.2,show (2:ℤ)*s.f-s.f=s.f by omega]
  have b := s.bits (2*s.f)
  have g := s.disj (3*s.f)
  rw [show (3:ℤ)*s.f-s.f=2*s.f by omega,show (3:ℤ)*s.f-2*s.f=s.f by omega] at g
  have := s.bits (3*s.f)
  have n := s.notNegative
  change s.F _ + s.G _ + s.lam ≤ 1 at g
  change _ ∨ _ ∧ s.G _ - s.H _ + s.lam*s.lam - 1*1 = 0
  rcases s.choice with a|a <;> rw [a] at g ⊢ <;> simp only [Int.cast_inj] <;> norm_num
  · have := n a
    omega
  · omega

theorem rigid (d : s.d = ((s.H (2*s.f)-s.lam^2 : ℤ):ℚ)) (i : ℤ) :
    s.err s.lam 0 i = 0 := by
  suffices ∀ j : ℕ, s.err s.lam 0 j = 0 by
    by_cases h : i < 0
    · exact s.startErr i (by omega)
    simpa [Int.toNat_of_nonneg (by omega : 0 ≤ i)] using this i.toNat
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hz : j = 0
    · exact s.startErr _ (by omega)
    have a := s.window s.lam 0 j (by
      intro t ht
      by_cases hn : t < 0
      · exact s.startErr t (by omega)
      simpa [Int.toNat_of_nonneg (by omega : 0 ≤ t)] using (ih t.toNat (by omega)))
    have e := a.1 j (by omega)
    have ee : s.F j + s.lam*s.G (j-s.f : ℤ) + s.H (2*s.f)*s.H (j-2*s.f : ℤ) =
        s.H j + 2*s.err s.lam 0 j := by
      apply Int.cast_injective (α:=ℚ)
      rw [cost,s.linear,d] at e
      unfold err
      push_cast at e ⊢
      linear_combination e
    have := s.disj j
    have := s.bits j
    have := s.bits (j-s.f:ℤ)
    have := s.bits (j-2*s.f:ℤ)
    have q := s.bits (2*s.f)
    have h : s.H (2*s.f) = 0 ∨ s.H (2*s.f) = 1 := by omega
    rcases h with h|h <;> rcases s.choice with l|l <;> rw [h,l] at ee <;> rw [l] <;> omega
end DiceCrossing.Indicators
