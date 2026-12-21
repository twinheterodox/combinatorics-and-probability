module

public import DiceCrossing.LastPositions
public import DiceCrossing.FirstDone
public import DiceCrossing.ReadLast
public import DiceCrossing.SolveLate

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial
variable {A B : Die} {P Q F J : ℚ[X]} {f g n m i j k : ℕ}

namespace Deal
variable (d : Deal A B)

open Layout Later
variable {t : Tri}

theorem equal_done (four : few A B) (law : Law d.t.a t)
    (p : d.t.p=2*d.t.f) (q : d.s.p=3*d.t.f) : False := by
  have := d.times
  obtain ⟨a,b,c⟩ := d.last_positions four p q.ge
  rw [ite_eq_left q] at b
  have e := d.low_valid four
  have s := (d.third_valid p (by omega) four).1
  have w := d.validAt four (d.occupied_four four p q.ge)
  have u := (alone_eq e.2 (d.solo_row p (by omega))).1
  rw [Together.eval_residual] at u
  have v : vTop (d.lineAt (2*d.t.f)) (d.lineAt (3*d.t.f)) d.t.a = d.s.u := by
    obtain ⟨_,y,_,l,g,z⟩ := of_decide_eq_true b
    have eq := s.2
    simp only [Row.mass,y,l,g,z,Nat.cast_one,Nat.cast_zero] at eq
    rw [vTop,u,Together.rest]
    linarith
  have z : condition (d.lineAt (2*d.t.f)) (d.lineAt (3*d.t.f))
      (d.lineAt (4*d.t.f)) d.t.a = 0 := by rw [condition,v,u,w.2,sub_self]
  have ex := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked _
    (List.mem_filter.mpr ⟨e.1,a⟩)) _ (List.mem_filter.mpr ⟨s.1,b⟩)) _
    (List.mem_filter.mpr ⟨w.1,c⟩)
  have h := at_pick law (d.lineAt (2*d.t.f)) (d.lineAt (3*d.t.f))
  rw [v,u] at h
  have prod := Plate.permits_of _ h (d.product_valid four) d.product_row
  have no := Interpolation.correct law (Later.fits law _ _ _ z) ex
  change (decide ((pick _ _ t).v.m=0) || !Plate.permits (pick _ _ t) productRow) = true at no
  rw [prod,Bool.not_true,Bool.or_false,decide_eq_true_eq] at no
  apply d.independentB
  let V := (pick (d.lineAt (2*d.t.f)) (d.lineAt (3*d.t.f)) t).v
  refine ⟨V.k+(V.l:ℚ),-(V.l:ℚ),?_⟩
  have u' : V.eval d.t.a = (1:ℤ)*d.s.u := h.right
  have m : V.m=0 := no
  rw [Tri.eval,m] at u'
  push_cast at u' ⊢
  linarith

theorem last_done (four : few A B) (law : Law d.t.a t)
    (p : d.t.p=2*d.t.f) (q : 3*d.t.f<d.s.p) : False := by
  have tm := d.times
  have late : 2*d.t.f < d.s.p := by omega
  obtain ⟨a,b,c⟩ := d.last_positions four p q.le
  rw [ite_eq_right q.ne'] at b
  have e := d.low_valid four
  have s := (d.third_valid p late four).1
  have live := d.occupied_four four p q.le
  have w := d.validAt four live
  have j : Layout.new (d.lineAt d.s.p) = true := decide_eq_true
    ⟨d.y_one rfl,d.g_zero (by omega),d.z_zero (by omega)⟩
  have v := d.validAt four (n:=d.s.p) (by intro x; rw [x] at j; contradiction)
  have un := List.all_eq_true.mp (List.all_eq_true.mp readLast _ (List.mem_filter.mpr ⟨e.1,a⟩))
    _ (List.mem_filter.mpr ⟨s.1,b⟩)
  obtain ⟨P,hp,pass⟩ := last_deck law (d.t.independent d.ga) d.independentB e v s
    (d.solo_row p late) j b un
  have prod := P.permits_of hp (d.product_valid four) d.product_row
  have fw := P.permits_of hp w c
  simp only [inLast,prod,fw,Bool.not_true,Bool.false_or,decide_eq_true_eq] at pass
  apply d.conflict four hp (invalid5 _ pass)
  intro rs hs
  have m := d.belongs hs (n:=2*d.t.f) (by intro x; rw [x] at a; contradiction)
  have n := d.belongs hs (n:=3*d.t.f) (by
    intro x; have y := d.l_one (n:=3*d.t.f) (by omega); rw [x] at y; contradiction)
  simp only [lastTest,d.required hs,Bool.and_eq_true,true_and]
  exact List.any_eq_true.mpr ⟨_,m,(Bool.and_eq_true ..).mpr ⟨a,List.any_eq_true.mpr
    ⟨_,n,(Bool.and_eq_true ..).mpr ⟨b,List.any_eq_true.mpr ⟨_,d.belongs hs live,c⟩⟩⟩⟩⟩

end Deal
end DiceCrossing
