module

public import DiceCrossing.FirstCells

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial
variable {A B : Die} {P Q F J : ℚ[X]} {f g n m i j k : ℕ}

namespace Deal
variable (d : Deal A B)

theorem small_cells (p : 2*d.t.f ≤ d.t.p) (h : n < 3*d.t.f) :
    (d.lineAt n).l=0 ∧ (d.lineAt n).g=0 ∧ (d.lineAt n).z=0 := by
  have := d.times
  exact ⟨d.l_zero (by omega),d.g_zero (by omega),d.z_zero (by omega)⟩

theorem below (p : 2*d.t.f ≤ d.t.p) (h : n < 3*d.t.f)
    (g : Probe) (g0 : g 1 = 0) (ga : g d.t.a = 0) :
    (d.lineAt n).r * g d.t.u + (d.lineAt n).y * g d.s.u +
      (d.lineAt n).k * g (d.t.a*d.s.a) = 0 := by
  have e := d.projected g g0 ga n
  obtain ⟨l,x,z⟩ := d.small_cells p h
  rw [←d.read_r,←d.read_y,←d.read_k,←d.read_l,←d.read_g,←d.read_z,l,x,z] at e
  simpa using e

theorem middle_bound : d.t.p ≤ 2*d.t.f := by
  by_contra! p
  obtain ⟨_,g,_,g0,_,ga,gn⟩ := pick_probes d.three_powers d.sum
  have := d.times
  have e := d.below p.le (n:=2*d.t.f) (by omega) g g0 ga
  rw [d.r_zero p,d.y_zero (by omega),d.core.1] at e
  exact gn (by simpa using e)

theorem independentB : ¬ affine (1-d.t.a) d.s.u := by
  rw [show 1-d.t.a=d.s.a by linarith [d.sum]]
  exact d.s.independent d.gb

theorem detectB (h : ∀ g : Probe, g 1 = 0 → g d.t.a = 0 → g d.s.u = 0) : False := by
  apply d.s.independent d.gb
  apply dual
  intro g g0 gb
  exact h g g0 (by rw [show d.t.a=1-d.s.a by linarith [d.sum],map_sub,g0,gb,sub_zero])

theorem tracks (p : 2*d.t.f ≤ d.t.p) :
    Tracks (stamp A 1) (stamp B 1) (stamp A d.t.a) (stamp B d.s.a) d.t.f := by
  have tm := d.times
  refine ⟨stamp_base d.t,stamp_base d.s,binary_stamp _ _,binary_stamp _ _,d.unit_bound,
    d.t.mid,by rw [←d.ef]; exact d.s.mid,binary_stamp _ _,binary_stamp _ _,tm.1,?_⟩
  intro i hi
  let m := d.t.f+i
  have lt : m < 2*d.t.f := by omega
  obtain ⟨r,e⟩ := d.row m
  obtain ⟨l,x,z⟩ := d.small_cells p (n:=m) (by omega)
  rw [←d.read_r,←d.read_y,←d.read_k,←d.read_l,←d.read_g,←d.read_z,l,x,z,
    d.r_zero (by omega),d.y_zero (by omega),d.k_zero (by omega)] at e
  simp only [Nat.cast_zero,Rat.cast_zero,zero_mul,add_zero] at e
  exact sub_eq_zero.mp (no_linear (d.t.irr d.h) e).2

def matchesFirst (i : ℕ) :=
  Copy (stamp A d.t.a) (stamp A 1) d.t.f (d.t.f+i) ∧
  Copy (stamp B d.s.a) (stamp B 1) d.t.f (d.t.f+i)

theorem reduced (p : d.t.p = 2*d.t.f) (h : d.matchesFirst d.t.f) :
    (d.lineAt (2*d.t.f)).i = 0 ∧ (d.lineAt (2*d.t.f)).j ≤ 1 := by
  obtain ⟨hp,hq⟩ := h
  have a : (stamp A d.t.a).coeff (d.t.f+d.t.f) = 0 := by
    have hi : PowerSeries.coeff (d.t.f+d.t.f) (ink A d.t.u) = 1 := by
      rw [ink_read,show d.t.f+d.t.f=d.t.p by omega,d.t.second]; simp
    simpa only [ink,Polynomial.coeff_coe] using ink_other _ hi d.t.ne.symm
  have e := hp.entry (stamp_base d.s)
  have b := hq.reverse (stamp_base d.t)
  rw [d.no_f,d.no_sides.1,a] at e
  rw [d.no_f,d.no_sides.2] at b
  have l := (binary_stamp B d.s.a (d.t.f+d.t.f)).bounds.2
  rw [two_mul]
  constructor
  · suffices ((d.lineAt (d.t.f+d.t.f)).i : ℚ) = 0 by exact_mod_cast this
    rw [d.read_i,cell,e]; norm_num
  suffices ((d.lineAt (d.t.f+d.t.f)).j : ℚ) ≤ 1 by exact_mod_cast this
  rw [d.read_j,cell,b]; linarith

theorem low_valid (four : few A B) :
    (d.lineAt (2*d.t.f)).Valid d.t.a d.t.u d.s.u := by
  apply d.validAt four
  intro e
  have a := d.core.1
  rw [e] at a
  contradiction

theorem product_valid (four : few A B) :
    (d.lineAt (d.t.p+d.s.p)).Valid d.t.a d.t.u d.s.u := by
  apply d.validAt four
  intro e
  have a := d.z_one (n:=d.t.p+d.s.p) rfl
  rw [e] at a
  contradiction

end Deal
end DiceCrossing
