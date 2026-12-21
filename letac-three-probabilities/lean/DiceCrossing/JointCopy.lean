module

public import DiceCrossing.Twice
public import DiceCrossing.JointTest

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial
variable {A B : Die} {P Q F J : ℚ[X]} {f g n m i j k : ℕ}

namespace Deal
variable (d : Deal A B)

open Together
variable {t : Tri}

theorem paired (p : d.t.p=2*d.t.f) (q : d.s.p=2*d.t.f)
    (g : Probe) (g0 : g 1 = 0) (ga : g d.t.a = 0) :
    g d.t.u + g d.s.u + g (d.t.a*d.s.a) = 0 := by
  have := d.times
  have e := d.below p.ge (n:=2*d.t.f) (by omega) g g0 ga
  rw [d.r_one p.symm,d.y_one q.symm,d.core.1] at e
  simpa using e

theorem shift_only (four : few A B) (p : d.t.p=2*d.t.f) (q : d.s.p=2*d.t.f)
    (hn : n < 3*d.t.f) (k : (d.lineAt n).k = 2) : Together.shift (d.lineAt n) = true := by
  obtain ⟨l,f,z⟩ := d.small_cells p.ge hn
  refine decide_eq_true ⟨k,?_,l,f,z⟩
  have w := d.validAt four (n:=n) (by intro e; rw [e] at k; contradiction)
  have c := cap _ w.1
  unfold Row.size at c
  have h (g : Probe) (g0 : g 1 = 0) (ga : g d.t.a = 0) :
      ((d.lineAt n).r-2:ℚ)*g d.t.u + ((d.lineAt n).y-2:ℚ)*g d.s.u=0 := by
    have e := d.below p.ge hn g g0 ga
    rw [k] at e
    push_cast at e
    linear_combination e - 2 * d.paired p q g g0 ga
  by_contra ne
  rcases show (d.lineAt n).r=(d.lineAt n).y ∨
      (d.lineAt n).r=2 ∧ (d.lineAt n).y=0 ∨
      (d.lineAt n).r=0 ∧ (d.lineAt n).y=2 by omega with a|⟨a,b⟩|⟨a,b⟩
  · obtain ⟨_,g,_,g0,_,ga,gn⟩ := pick_probes d.three_powers d.sum
    have r := h g g0 ga
    rw [a,←mul_add] at r
    rcases mul_eq_zero.mp r with he|he
    · have : (d.lineAt n).y = 2 := by exact_mod_cast sub_eq_zero.mp he
      omega
    exact gn (by linarith [d.paired p q g g0 ga])
  · apply d.detectB
    intro g g0 ga
    have r := h g g0 ga
    rw [a,b] at r
    push_cast at r
    linarith
  apply d.t.independent d.ga
  apply dual
  intro g g0 ga
  have r := h g g0 ga
  rw [a,b] at r
  push_cast at r
  linarith

theorem no_joint (four : few A B) (law : Law d.t.a t)
    (p : d.t.p=2*d.t.f) (q : d.s.p=2*d.t.f) : False := by
  have tm := d.times
  have e := d.low_valid four
  have l := d.l_one (n:=3*d.t.f) (by omega)
  have g := d.g_one (n:=3*d.t.f) (by omega)
  have z := d.z_zero (n:=3*d.t.f) (by omega)
  have s := d.validAt four (n:=3*d.t.f) (by intro x; rw [x] at l; contradiction)
  have he : initial (d.lineAt (2*d.t.f)) = true :=
    decide_eq_true ⟨d.r_one p.symm,d.y_one q.symm,d.core⟩
  have hs : Together.next (d.lineAt (3*d.t.f)) = true := decide_eq_true ⟨l,g,z⟩
  have cp : d.matchesFirst d.t.f := by
    apply d.common_copy four p.ge
    intro i _ hi hk
    have hw := d.shift_only four p q (by omega) hk
    have w := d.validAt four (n:=2*d.t.f+i) (by intro x; rw [x] at hk; contradiction)
    have ex := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp shifts _
      (List.mem_filter.mpr ⟨e.1,he⟩)) _ (List.mem_filter.mpr ⟨s.1,hs⟩)) _
      (List.mem_filter.mpr ⟨w.1,hw⟩)
    exact impossible law d.t.other.1 d.s.other.1 e.2 s.2 w.2
      ⟨d.r_one p.symm,d.y_one q.symm,d.core.2.1,d.core.2.2.1,d.core.2.2.2,l,g,z⟩ ex
  have i := (d.reduced p cp).1
  have j : (d.lineAt (2*d.t.f)).j = 0 := by
    have b := cp.2.reverse (stamp_base d.t)
    have hi : PowerSeries.coeff (d.t.f+d.t.f) (ink B d.s.u) = 1 := by
      rw [ink_read,show d.t.f+d.t.f=d.s.p by omega,d.s.second]; simp
    have a := ink_other _ hi d.s.ne.symm
    rw [ink,Polynomial.coeff_coe] at a
    apply Nat.cast_injective (R:=ℚ)
    rw [two_mul,d.read_j,cell,b,d.no_f,d.no_sides.2,a]; norm_num
  have eq : d.lineAt (2*d.t.f) = start := by
    obtain ⟨r,y,k,x,b,v⟩ := of_decide_eq_true he
    let w := d.lineAt (2*d.t.f)
    have hw : w = Row.mk w.i w.j w.r w.y w.k w.l w.g w.z := rfl
    unfold w at hw
    rw [hw,i,j,r,y,k,x,b,v]; rfl
  obtain ⟨k0,wl,wk⟩ := d.thirds p cp
  have wz := d.z_one (n:=4*d.t.f) (by omega)
  have w := d.validAt four (n:=4*d.t.f) (by intro x; rw [x] at wz; contradiction)
  have wg : (d.lineAt (4*d.t.f)).g = (d.lineAt (3*d.t.f)).y := by
    have b := cp.1.hit d.s.bot
    rw [show d.s.p+(d.t.f+d.t.f)=4*d.t.f by omega,show d.s.p+d.t.f=3*d.t.f by omega,
      mul_comm (stamp B d.s.u),mul_comm (stamp B d.s.u),d.no_sides.1] at b
    have hi : PowerSeries.coeff (d.t.f+d.t.f) (ink A d.t.u) = 1 := by
      rw [ink_read,show d.t.f+d.t.f=d.t.p by omega,d.t.second]; simp
    have a := ink_other _ hi d.t.ne.symm
    rw [ink,Polynomial.coeff_coe] at a
    apply Nat.cast_injective (R:=ℚ)
    rw [d.read_g,d.read_y,cell,cell,b,a]; ring
  rw [j,add_zero] at wl
  have ex := List.all_eq_true.mp (List.all_eq_true.mp aligned _
      (List.mem_filter.mpr ⟨s.1,decide_eq_true ⟨k0.trans j,l,g,z⟩⟩)) _
      (List.mem_filter.mpr ⟨w.1,decide_eq_true ⟨wk,wl,wg,wz⟩⟩)
  rw [eq] at e
  exact impossible law d.t.other.1 d.s.other.1 e.2 s.2 w.2 ⟨rfl,rfl,rfl,rfl,rfl,l,g,z⟩ ex

end Deal
end DiceCrossing
