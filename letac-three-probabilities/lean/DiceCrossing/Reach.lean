module

public import DiceCrossing.Clean

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls
variable {A B : Die}

namespace Deal
variable (d : Deal A B)

theorem grid (c : CubicProbe d.t.a d.s.a) :
    entry A d.t.f = d.t.a ∧ entry B d.t.f = d.s.a ∧ entry A (2*d.t.f) = d.t.u ∧
      (entry B (2*d.t.f) = d.s.u ∨ entry B (3*d.t.f) = d.s.u) := by
  obtain ⟨p,q⟩ := d.orders c
  refine ⟨entry_first d.t,by rw [←d.ef]; exact entry_first d.s,by rw [←p]; exact entry_second d.t,?_⟩
  rcases q with e|e
  · left; rw [←e]; exact entry_second d.s
  right; rw [←e]; exact entry_second d.s

theorem reach (c : CubicProbe d.t.a d.s.a) : full A B d.t.f 5 := by
  obtain ⟨a,b,u,v⟩ := d.grid c
  have ha := d.t.small
  have hb := d.s.small
  have hu := d.t.other
  have hv := d.s.other
  have x : entry A d.t.f ≠ 0 := a ▸ ha.1.ne'
  have y : entry B d.t.f ≠ 0 := b ▸ hb.1.ne'
  have z : entry A (2*d.t.f) ≠ 0 := u ▸ hu.1.ne'
  have la : entry A d.t.f ≠ 1 := a ▸ ha.2.ne
  have lu : entry A (2*d.t.f) ≠ 1 := u ▸ hu.2.ne
  have l : full A B d.t.f 3 := by
    intro j hj hj'
    interval_cases j
    · exact found d.h x (show entry B 0 ≠ 0 by rw [entry_base d.s]; exact one_ne_zero)
        (.inl la) (by omega)
    · exact found d.h x y (.inl la) (by omega)
    exact found d.h z y (.inl lu) (by omega)
  intro j hj he
  by_cases hj' : j ≤ 3
  · exact l j hj hj'
  rcases v with h|h
  · have h0 : entry B (2*d.t.f) ≠ 0 := h ▸ hv.1.ne'
    rcases (show j=4 ∨ j=5 by omega) with rfl|rfl
    · exact found d.h z h0 (.inl lu) (by omega)
    by_cases hz : entry A (3*d.t.f) = 0
    swap
    · exact found d.h hz h0 (.inr (h ▸ hv.2.ne)) (by omega)
    by_cases hz' : entry B (3*d.t.f) = 0
    swap
    · exact found d.h z hz' (.inl lu) (by omega)
    obtain ⟨da,db⟩ := both_down d c
    have e := l.line d.h d.t.pos da db (by decide) (by decide)
    simp only [sum_range_succ,sum_range_zero] at e
    norm_num [hz,hz',a,b,u,h] at e
    linarith [mul_lt_mul_of_pos_right hu.2 hb.1,mul_lt_mul_of_pos_left hv.2 ha.1,d.sum]
  have h0 : entry B (3*d.t.f) ≠ 0 := h ▸ hv.1.ne'
  rcases (show j=4 ∨ j=5 by omega) with rfl|rfl
  · exact found d.h x h0 (.inl la) (by omega)
  exact found d.h z h0 (.inl lu) (by omega)

end Deal
end DiceCrossing
