module

public import DiceCrossing.Twice

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial
variable {A B : Die} {P Q F J : ℚ[X]} {f g n m i j k : ℕ}

namespace Deal
variable (d : Deal A B)

variable (p : d.t.p=2*d.t.f) (q : 2*d.t.f<d.s.p)
include p q

theorem late_relation (hn : n < 3*d.t.f) (g : Probe) (g0 : g 1=0) (ga : g d.t.a=0) :
    ((d.lineAt n).r - (d.lineAt n).k : ℚ)*g d.t.u + (d.lineAt n).y*g d.s.u = 0 := by
  have := d.times
  have x := d.below p.ge (n:=2*d.t.f) (by omega) g g0 ga
  rw [d.r_one p.symm,d.y_zero q,d.core.1] at x
  simp only [Nat.cast_zero,Nat.cast_one,one_mul,zero_mul,add_zero] at x
  linear_combination d.below p.ge hn g g0 ga - ((d.lineAt n).k:ℚ)*x

theorem late_match (hn : n < 3*d.t.f) (hy : n < d.s.p) :
    (d.lineAt n).r = (d.lineAt n).k := by
  by_contra ne
  apply d.t.independent d.ga
  apply dual
  intro g g0 ga
  have e := d.late_relation p q hn g g0 ga
  rw [d.y_zero hy,Nat.cast_zero,zero_mul,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (by exact_mod_cast ne))

theorem solo_row : Layout.solo (d.lineAt (2*d.t.f)) = true :=
  decide_eq_true ⟨d.r_one p.symm,d.y_zero q,d.core⟩

theorem third_valid (four : few A B) :
    (d.lineAt (3*d.t.f)).Valid d.t.a d.t.u d.s.u ∧
    Layout.alone (d.lineAt (3*d.t.f)) = true := by
  have tm := d.times
  have l := d.l_one (n:=3*d.t.f) (by omega)
  exact ⟨d.validAt four (by intro e; rw [e] at l; contradiction),
    decide_eq_true ⟨l,d.g_zero (by omega),d.z_zero (by omega)⟩⟩

theorem late_copy (four : few A B) (hi : i ≤ d.t.f) (h : 2*d.t.f+i ≤ d.s.p) :
    d.matchesFirst i ∧ Copy (stamp A d.t.u) (stamp A 1) (2*d.t.f) (2*d.t.f+i) := by
  induction i with
  | zero =>
    exact ⟨⟨Copy.base (d.tracks p.ge).first,Copy.base (d.tracks p.ge).second⟩,
      Copy.base (p ▸ d.t.bot)⟩
  | succ i ih =>
    obtain ⟨m,r⟩ := ih (by omega) (by omega)
    have eq := d.late_match p q (n:=2*d.t.f+i) (by omega) (by omega)
    have e := r.entry (stamp_base d.s)
    have du : (stamp A 1*stamp B 1).coeff i = d.units i := (d.read_units i).symm
    rw [du] at e
    have re := d.read_r (2*d.t.f+i)
    rw [eq,cell,e] at re
    rcases d.jump four p.ge hi m with h'|⟨_,k,z,b,_⟩
    · refine ⟨h',r.next ?_⟩
      have k : (d.lineAt (2*d.t.f+i)).k = d.units i := by
        by_cases pos : 0 < i
        · apply Nat.cast_injective (R:=ℚ)
          have l := h'.1 (d.t.f+i) (by omega)
          have u := h'.2 (d.t.f+i) (by omega)
          rw [coeff_sub,coeff_X_pow_mul',ite_eq_left (by omega),Nat.add_sub_cancel_left] at l u
          rw [d.read_k,cell,(d.tracks p.ge).transfer pos m.1 m.2,du,l,u]; ring
        have z : i = 0 := by omega
        subst i
        rw [Nat.add_zero,d.core.1]
        apply Nat.cast_injective (R:=ℚ)
        rw [←du,mul_coeff_zero,stamp_base d.t,stamp_base d.s,Nat.cast_one,one_mul]
      rw [k] at re
      linarith
    rw [k,z,b] at re
    push_cast at re
    linarith [(binary_stamp A d.t.u (2*d.t.f+i)).bounds.2]

end Deal
end DiceCrossing
