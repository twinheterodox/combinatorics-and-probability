module

public import DiceCrossing.Options

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

namespace Indicators
variable (s : Indicators)

theorem recurrence (d : s.d = ((2-s.lam^2 : ℤ):ℚ)) {i : ℤ}
    (e : s.cost s.lam 1 i = 0) :
    s.F i = 2*s.G i - s.lam*s.G (i-s.f) + 2*s.G (i-2*s.f) - s.H i
    + 2*s.lam*s.H (i-s.f) - 4*s.H (i-2*s.f) + 2*s.lam*s.H (i-3*s.f) - s.H (i-4*s.f) := by
  apply Int.cast_injective (α:=ℚ)
  rw [cost,s.linear,d] at e
  push_cast at e ⊢
  linear_combination e

set_option maxHeartbeats 1000000 in
theorem advance (d : s.d = ((2-s.lam^2 : ℤ):ℚ)) (i : ℤ)
    (h0 : s.cost s.lam 1 i = 0) (h1 : s.cost s.lam 1 (i+s.f) = 0)
    (h2 : s.cost s.lam 1 (i+2*s.f) = 0)
    (a : s.err s.lam 1 (i-s.f) = 0) (b : s.err s.lam 1 (i-2*s.f) = 0) :
    s.err s.lam 1 i = 0 := by
  have r0 := s.recurrence d h0
  have r1 := s.recurrence d h1
  have r2 := s.recurrence d h2
  have c0 := s.disj i
  have c1 := s.disj (i+s.f)
  have c2 := s.disj (i+2*s.f)
  have c3 := s.disj (i+3*s.f)
  have p0 := s.bits i
  have p1 := s.bits (i+s.f)
  have p2 := s.bits (i+2*s.f)
  have p3 := s.bits (i+3*s.f)
  have m1 := s.bits (i-s.f)
  have m2 := s.bits (i-2*s.f)
  have m3 := s.bits (i-3*s.f)
  have m4 := s.bits (i-4*s.f)
  unfold err at a b ⊢
  simp only [show i-s.f-s.f = i-2*s.f by omega,
    show i-s.f-2*s.f = i-3*s.f by omega,
    show i-2*s.f-s.f = i-3*s.f by omega,
    show i-2*s.f-2*s.f = i-4*s.f by omega] at a b
  simp only [add_sub_cancel_right,show i+s.f-2*s.f = i-s.f by omega,
    show i+s.f-3*s.f = i-2*s.f by omega,
    show i+s.f-4*s.f = i-3*s.f by omega] at r1 c1
  simp only [add_sub_cancel_right,show i+2*s.f-s.f = i+s.f by omega,
    show i+2*s.f-3*s.f = i-s.f by omega,
    show i+2*s.f-4*s.f = i-2*s.f by omega] at r2 c2
  rw [show i+3*s.f-s.f = i+2*s.f by omega,
    show i+3*s.f-2*s.f = i+s.f by omega] at c3
  have key : s.F i + s.lam*s.G (i-s.f) =
      2*(s.G i - s.H i + s.lam*s.H (i-s.f) - 1*s.H (i-2*s.f)) + s.H i + s.H (i-4*s.f) := by
    linear_combination r0 + 2*b
  clear r0
  have ab : s.lam*s.G (i-s.f) ≤ s.G (i-s.f) ∧ 0 ≤ s.lam*s.G (i-s.f) := by
    rcases s.choice with l|l <;> rw [l] <;> omega
  have force : s.G i - s.H i + s.lam*s.H (i-s.f) - 1*s.H (i-2*s.f) = 0 ∨
      s.H i = 1 ∧ s.H (i-4*s.f) = 1 ∧ s.lam*s.G (i-s.f) = 0 ∧
      s.G i - s.H i + s.lam*s.H (i-s.f) - 1*s.H (i-2*s.f) = -1 := by
    clear * - key ab c0 p0 m2 m4
    omega
  rcases force with e|⟨hi,hm,hl,he⟩
  · exact e
  have hg : s.G (i+s.f) = 0 := by clear * - c2 p1 p2 hi; omega
  exfalso
  clear key ab
  rcases s.choice with l|l
  · rw [l] at b he r2
    have := show s.H (i-2*s.f) = 0 by clear * - b hm m2; omega
    clear * - this he r2 hi p2
    omega
  rw [l] at a b hl he r1 r2
  have ht : s.H (i-s.f) = 0 ∧ s.H (i-2*s.f) = s.H (i-3*s.f) := by
    clear * - a b hl hm m1 m2
    omega
  have hu : s.G i = s.H (i-2*s.f) := by clear * - he hi ht; omega
  have hv : s.H (i+s.f) = 1 ∧ s.G i = 0 := by
    clear * - r1 hu ht hg hi hl p1 c1 p0
    omega
  clear * - c3 hv hg p2 p3 r2 ht hi m3
  omega
end Indicators
end DiceCrossing
