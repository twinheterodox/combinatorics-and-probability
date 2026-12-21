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
theorem last_positions (four : few A B) (p : d.t.p=2*d.t.f)
    (q : 3*d.t.f ≤ d.s.p) :
    Later.second (d.lineAt (2*d.t.f)) = true ∧
    Later.third (d.lineAt (2*d.t.f)) (if d.s.p = 3*d.t.f then 1 else 0)
      (d.lineAt (3*d.t.f)) = true ∧
    Later.fourth (d.lineAt (2*d.t.f)) (d.lineAt (3*d.t.f)) (d.lineAt (4*d.t.f)) = true := by
  have tm := d.times
  have late : 2*d.t.f < d.s.p := by omega
  obtain ⟨m,r⟩ := d.late_copy p late four (i:=d.t.f) le_rfl (by omega)
  obtain ⟨i,j⟩ := d.reduced p m
  obtain ⟨k,l,z⟩ := d.thirds p m
  have y : (d.lineAt (3*d.t.f)).y = if d.s.p=3*d.t.f then 1 else 0 := by
    split
    · exact d.y_one (by omega)
    exact d.y_zero (by omega)
  have g : (d.lineAt (4*d.t.f)).g = (d.lineAt (3*d.t.f)).y := by
    rw [y]
    split
    · exact d.g_one (by omega)
    exact d.g_zero (by omega)
  have hr : (d.lineAt (3*d.t.f)).r ≤ 1 := by
    have e := r.entry (stamp_base d.s)
    rw [show 2*d.t.f+d.t.f=3*d.t.f by omega,d.no_f,d.no_sides.1,zero_add,sub_zero] at e
    suffices ((d.lineAt (3*d.t.f)).r : ℚ) ≤ 1 by exact_mod_cast this
    rw [d.read_r,cell,e]
    exact (binary_stamp ..).bounds.2
  exact ⟨decide_eq_true ⟨i,j,of_decide_eq_true (d.solo_row p late)⟩,decide_eq_true
    ⟨hr,y,k,of_decide_eq_true (d.third_valid p late four).2⟩,
    decide_eq_true ⟨z,l.trans (Nat.add_comm ..),g,d.z_zero (by omega)⟩⟩

theorem occupied_four (four : few A B) (p : d.t.p=2*d.t.f)
    (q : 3*d.t.f ≤ d.s.p) : d.lineAt (4*d.t.f) ≠ blank := by
  have tm := d.times
  intro none
  obtain ⟨_,s,w⟩ := d.last_positions four p q
  obtain ⟨_,_,k,l,g,z⟩ := of_decide_eq_true s
  rw [none] at w
  obtain ⟨wk,wl,wg,_⟩ := of_decide_eq_true w
  simp only [blank] at wk wl wg
  obtain ⟨i,j,r,y,c⟩ : (d.lineAt (3*d.t.f)).i=0 ∧ (d.lineAt (3*d.t.f)).j=0 ∧
      (d.lineAt (3*d.t.f)).r=0 ∧ (d.lineAt (3*d.t.f)).y=0 ∧
      (d.lineAt (3*d.t.f)).k=0 := by omega
  have e := (d.third_valid p (by omega) four).1.2
  simp [Row.mass,i,j,r,y,c,l,g,z] at e
  nlinarith [d.t.other.1,d.t.other.2,d.t.small.1]

end Deal
end DiceCrossing
