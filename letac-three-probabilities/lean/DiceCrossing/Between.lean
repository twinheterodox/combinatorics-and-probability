module

public import DiceCrossing.LateCopy

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial
variable {A B : Die} {P Q F J : ℚ[X]} {f g n m i j k : ℕ}

namespace Deal
variable (d : Deal A B)

open Layout
theorem miss (four : few A B) (p : d.t.p=2*d.t.f)
    (q : 2*d.t.f<d.s.p) (h : d.s.p<3*d.t.f) :
    between (d.lineAt d.s.p) = true ∧
    companion (d.lineAt d.s.p) (d.lineAt (d.s.p+d.t.f)) = true := by
  have tm := d.times
  let i := d.s.p - 2*d.t.f
  have pos : 0 < i := by omega
  have hi : i < d.t.f := by omega
  have qi : 2*d.t.f+i = d.s.p := by omega
  obtain ⟨m,r⟩ := d.late_copy p q four hi.le qi.le
  have y := d.y_one (n:=d.s.p) rfl
  have ne : (d.lineAt d.s.p).r ≠ (d.lineAt d.s.p).k := by
    intro eq
    apply d.detectB
    intro g g0 ga
    have e := d.late_relation p q h g g0 ga
    simpa [eq,y] using e
  obtain ⟨l,g,z⟩ := d.small_cells p.ge h
  have a := m.2.hit d.t.bot
  rw [show d.t.p+(d.t.f+i)=d.s.p+d.t.f by omega,show d.t.p+i=d.s.p by omega] at a
  have l' := d.read_l (d.s.p+d.t.f)
  have rr := d.read_r d.s.p
  rw [cell] at rr
  rw [cell,a,←rr] at l'
  have goal : ((d.lineAt d.s.p).k=2 ∧ (d.lineAt d.s.p).r≤1 ∨
      (d.lineAt d.s.p).k=1 ∧ ((d.lineAt d.s.p).r=0 ∨ (d.lineAt d.s.p).r=2) ∨
      (d.lineAt d.s.p).k=0 ∧ (d.lineAt d.s.p).r=1) ∧
      (d.lineAt (d.s.p+d.t.f)).l=(d.lineAt d.s.p).r+
        (if (d.lineAt d.s.p).k=2 then 1 else 0) := by
    have du : (stamp A 1*stamp B 1).coeff i = d.units i := (d.read_units i).symm
    have re := d.read_r d.s.p
    have e := r.entry (stamp_base d.s)
    rw [qi,du] at e
    rw [cell,e] at re
    have b := (binary_stamp A d.t.u d.s.p).bounds
    have c := (binary_stamp A 1 i).bounds
    rcases d.jump four p.ge hi m with cp|⟨_,k,u,v,w,t⟩
    · have x := cp.1 (d.t.f+i) (by omega)
      have j := cp.2 (d.t.f+i) (by omega)
      rw [coeff_sub,coeff_X_pow_mul',ite_eq_left (by omega),Nat.add_sub_cancel_left] at x j
      have eq := (d.tracks p.ge).transfer pos m.1 m.2
      rw [qi,x,j,du,add_zero,add_zero] at eq
      have k : (d.lineAt d.s.p).k=d.units i :=
        Nat.cast_injective (R:=ℚ) ((d.read_k _).trans eq)
      have rle : (d.lineAt d.s.p).r ≤ d.units i+1 := by
        suffices ((d.lineAt d.s.p).r : ℚ) ≤ d.units i+1 by exact_mod_cast this
        linarith
      have bound := d.binary i
      refine ⟨by omega,?_⟩
      rw [ite_eq_right (by omega),Nat.add_zero]
      apply Nat.cast_injective (R:=ℚ)
      linarith
    rw [qi] at k
    rw [u,v,Nat.cast_zero] at re
    rw [t,w,sub_zero] at l'
    have rle : (d.lineAt d.s.p).r ≤ 1 := by
      suffices ((d.lineAt d.s.p).r : ℚ) ≤ 1 by exact_mod_cast this
      linarith
    exact ⟨Or.inl ⟨k,rle⟩,by rw [ite_eq_left k]; exact_mod_cast l'⟩
  exact ⟨decide_eq_true ⟨y,l,g,z,goal.1⟩,decide_eq_true
    ⟨goal.2,d.g_one (by omega),d.z_zero (by omega)⟩⟩

end Deal
end DiceCrossing
