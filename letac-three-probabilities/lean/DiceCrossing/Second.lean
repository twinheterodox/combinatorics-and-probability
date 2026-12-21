module

public import DiceCrossing.Early

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

namespace Indicators
variable (s : Indicators)

theorem choice : s.lam = 0 ∨ s.lam = 1 := by
  unfold lam
  have := s.bits s.f
  omega

theorem firstBlock (i : ℤ) (hi : i < 2*s.f) : s.err s.lam 0 i = 0 := by
  have p := s.pos
  by_cases h : i ≤ s.f
  · exact s.startErr i h
  have a := s.window s.lam 0 (s.f+1) (fun t ht => s.startErr t (by omega))
  have e := a.1 i (by omega)
  have l := s.before (i-s.f) (by omega)
  have b := s.bits i
  have b' := s.bits (i-s.f)
  have c := s.disj i
  have := s.bits (i-2*s.f)
  rw [cost,s.linear] at e
  simp [(s.neg (i-2*s.f) (by omega)).2.2] at e
  rcases s.choice with h0 | h1
  · rw [h0] at e ⊢
    simp [err] at e ⊢
    norm_cast at e
    omega
  · rw [h1] at e ⊢
    simp [err] at e ⊢
    norm_num at e
    norm_cast at e
    omega

theorem second : s.d = (2*s.G (2*s.f) - s.H (2*s.f) + s.lam^2 : ℤ) := by
  have p := s.pos
  have a := s.window s.lam 0 (2*s.f) (fun t ht => s.firstBlock t (by omega))
  have e := a.1 (2*s.f) (by omega)
  simp [cost,s.linear,s.ends.2.2,s.ends.2.1,s.start.2.2,sub_self,
    show (2:ℤ)*s.f-s.f = s.f by omega] at e
  unfold lam at *
  push_cast
  linarith

theorem notNegative (h : s.lam = 0) (g : s.G (2*s.f) = 0) : s.H (2*s.f) = 0 := by
  by_contra hh
  have a := s.bits (2*s.f)
  have hh' : s.H (2*s.f) = 1 := by omega
  have d := s.second
  rw [g,hh',h] at d
  norm_num at d
  have w := s.window s.lam 0 (2*s.f) (fun t ht => s.firstBlock t (by omega))
  have e := w.2
  rw [h] at e
  simp [cost,err,s.linear,h,d,g,hh',show 2*((2:ℤ)*s.f)-2*s.f=2*s.f by omega] at e
  have b := s.bits (2*(2*s.f))
  have j := s.disj (2*(2*s.f))
  rw [show (2:ℤ)*(2*s.f)-2*s.f=2*s.f by omega] at j
  have := s.bits (2*(2*s.f)-s.f)
  norm_cast at e
  push_cast at e
  omega
end Indicators
end DiceCrossing
