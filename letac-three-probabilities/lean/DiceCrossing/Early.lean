module

public import DiceCrossing.Indicators

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

namespace Indicators
variable (s : Indicators)

theorem ends :
    s.F s.f = 0 ∧ s.G s.f = 0 ∧ s.F (2*s.f) = 0 := by
  have p := s.start
  have a := s.disj s.f
  have b := s.disj (2*s.f)
  rw [sub_self] at a
  rw [show 2*(s.f:ℤ)-s.f = s.f by omega,sub_self] at b
  have := s.bits (s.f-2*(s.f:ℤ))
  have := s.bits s.f
  have := s.bits (2*s.f)
  omega

theorem before (i : ℤ) (hi : i < s.f) :
    s.F i = s.G i ∧ s.G i = s.H i := by
  suffices ∀ j : ℕ, j < s.f → s.F j = s.G j ∧ s.G j = s.H j by
    by_cases h : i < 0
    · have := s.neg i h; omega
    simpa [Int.toNat_of_nonneg (by omega : 0 ≤ i)] using this i.toNat (by omega)
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hz : j = 0
    · subst j; simp [s.start.1,s.start.2.1,s.start.2.2]
    have a := s.window 0 0 j (by
      intro t ht
      simp only [err,zero_mul,add_zero,sub_zero,sub_eq_zero]
      by_cases hn : t < 0
      · have := s.neg t hn; omega
      simpa [Int.toNat_of_nonneg (by omega : 0 ≤ t)] using (ih t.toNat (by omega) (by omega)).2)
    have e := a.1 j (by omega)
    simp [cost,(s.neg (j-s.f : ℤ) (by omega)).2.1,(s.neg (j-2*s.f : ℤ) (by omega)).2.2] at e
    have ee : s.F j - 2*s.G j + s.H j = 0 := by exact_mod_cast e
    have := s.bits j
    omega

def lam := s.H s.f

theorem startErr (i : ℤ) (hi : i ≤ s.f) : s.err s.lam 0 i = 0 := by
  rw [err,zero_mul,sub_zero]
  rcases hi.eq_or_lt with h|h
  · subst i
    rw [sub_self,s.start.2.2,s.ends.2.1,lam]; ring
  rw [(s.neg _ (sub_neg.mpr h)).2.2,(s.before _ h).2]; ring

theorem linear : s.c = -(s.lam:ℚ) := by
  have a := s.window s.lam 0 (s.f+1) (fun i hi => s.startErr i (by omega))
  have p := s.pos
  have e := a.1 s.f (by omega)
  simp [cost,s.ends.1,s.ends.2.1,s.start.2.1,s.start.2.2,
    (s.neg (s.f-2*s.f : ℤ) (by omega)).2.2,lam] at e
  unfold lam
  linarith
end Indicators
end DiceCrossing
