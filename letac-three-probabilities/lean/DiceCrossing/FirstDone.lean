module

public import DiceCrossing.Combine
public import DiceCrossing.Cleared
public import DiceCrossing.SolvePair
public import DiceCrossing.ReadFirst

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

theorem conflict (four : few A B) {P : Plate} (h : P.At d.t.a d.t.u d.s.u)
    {test : List Row → Bool} (bad : invalid test P)
    (needs : ∀ rs, Cross.Listed d.colors (codes rs) → test rs = true) : False := by
  obtain ⟨ws,e⟩ := bad
  exact exclusion d.baseTags needs ws (d.listed four h) e

theorem early_done (four : few A B) {t : Tri} (law : Law d.t.a t) (hp : d.t.p < 2*d.t.f) :
    False := by
  have tm := d.times
  have q := (d.before_mid hp).1
  have h₁ : early (d.lineAt d.t.p) = true := decide_eq_true
    ⟨d.r_one rfl,d.y_one q,d.k_zero (by omega),d.l_zero (by omega),d.g_zero (by omega),
      d.z_zero (by omega)⟩
  have p := d.validAt four (n:=d.t.p) (by
    intro e; have r := d.r_one (n:=d.t.p) rfl; rw [e] at r; contradiction)
  have e := d.low_valid four
  have h₂ : two (d.lineAt (2*d.t.f)) = true := decide_eq_true
    ⟨unequal law p.2 e.2 h₁ d.core,d.core⟩
  have h₃ : Together.next (d.lineAt (d.t.p+d.t.f)) = true :=
    decide_eq_true ⟨d.l_one rfl,d.g_one (by omega),d.z_zero (by omega)⟩
  have s := d.validAt four (n:=d.t.p+d.t.f) (by
    intro x; have l := d.l_one (n:=d.t.p+d.t.f) rfl; rw [x] at l; contradiction)
  obtain ⟨P,h,pass⟩ := pair_deck law (d.t.independent d.ga) d.independentB p e s h₁ h₂ h₃
    (List.all_eq_true.mp readFirst _ (List.mem_filter.mpr ⟨p.1,h₁⟩))
  have prod := P.permits_of h (d.product_valid four) d.product_row
  simp only [inFirst,prod,Bool.not_true,Bool.false_or,decide_eq_true_eq] at pass
  apply d.conflict four h (invalid1 _ pass)
  intro rs hs
  simp only [firstTest,d.required hs,d.need_copy hs h₂ 1 0 (by decide) (by decide),
    d.need_copy hs h₂ 0 1 (by decide) (by decide),Bool.and_self]

end Deal
end DiceCrossing
