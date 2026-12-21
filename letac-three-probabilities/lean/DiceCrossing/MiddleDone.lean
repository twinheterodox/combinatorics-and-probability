module

public import DiceCrossing.Between
public import DiceCrossing.FirstDone
public import DiceCrossing.UnionMid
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

open Layout
theorem choice (four : few A B) (p : d.t.p=2*d.t.f) :
    low (d.lineAt (2*d.t.f)) = true ∨ ∃ n, doubleRow (d.lineAt n) = true := by
  by_cases h : ∃ n, doubleRow (d.lineAt n) = true
  · exact Or.inr h
  left
  apply decide_eq_true
  apply d.reduced p
  apply d.common_copy four p.ge
  intro i _ hi k
  exact h ⟨_,decide_eq_true ⟨k.ge,d.small_cells p.ge (by omega)⟩⟩

theorem middle_done (four : few A B) {t : Tri} (law : Law d.t.a t)
    (p : d.t.p=2*d.t.f) (q : 2*d.t.f<d.s.p) (h : d.s.p<3*d.t.f) : False := by
  have tm := d.times
  have r := d.solo_row p q
  have e := d.low_valid four
  have y := d.y_one (n:=d.s.p) rfl
  have v := d.validAt four (n:=d.s.p) (by intro x; rw [x] at y; contradiction)
  obtain ⟨s,a⟩ := d.third_valid p q four
  obtain ⟨b,c⟩ := d.miss four p q h
  have un := List.all_eq_true.mp (List.all_eq_true.mp united _ (List.mem_filter.mpr ⟨e.1,r⟩))
    _ (List.mem_filter.mpr ⟨v.1,b⟩)
  obtain ⟨P,hp,pass⟩ := between_deck law (d.t.independent d.ga) d.independentB e v s r b a un
  have cn : d.lineAt (d.s.p+d.t.f) ≠ blank := by
    intro x; have g := d.g_one (n:=d.s.p+d.t.f) (by omega); rw [x] at g; contradiction
  have ok : (low (d.lineAt (2*d.t.f)) || P.permits doubleRow) = true := by
    rw [Bool.or_eq_true]
    rcases d.choice four p with l|⟨n,j⟩
    · exact Or.inl l
    exact Or.inr (P.permits_of hp (d.validAt four (by
      intro x; rw [x] at j; contradiction)) j)
  have prod := P.permits_of hp (d.product_valid four) d.product_row
  have comp := P.permits_of hp (d.validAt four cn) c
  simp only [inMiddle,prod,comp,ok,Bool.not_true,Bool.false_or,decide_eq_true_eq] at pass
  apply d.conflict four hp (invalid3 _ pass)
  intro rs hs
  have m : d.lineAt (2*d.t.f) ∈ rs := d.belongs hs (by
    intro x; rw [x] at r; contradiction)
  have z := d.belongs hs (n:=d.s.p) (by intro x; rw [x] at y; contradiction)
  simp only [middleTest,d.required hs,Bool.and_eq_true,true_and]
  refine ⟨List.any_eq_true.mpr ⟨_,m,(Bool.and_eq_true ..).mpr ⟨r,?_⟩⟩,
    List.any_eq_true.mpr ⟨_,z,(Bool.and_eq_true ..).mpr ⟨b,List.any_eq_true.mpr
      ⟨_,d.belongs hs cn,c⟩⟩⟩⟩
  rw [Bool.or_eq_true]
  rcases d.choice four p with l|⟨n,j⟩
  · exact Or.inl l
  exact Or.inr (List.any_eq_true.mpr ⟨_,d.belongs hs (by
    intro x; rw [x] at j; contradiction),j⟩)

end Deal
end DiceCrossing
