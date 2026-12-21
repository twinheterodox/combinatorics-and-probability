module

public import DiceCrossing.CrossEliminate
public import DiceCrossing.Deck

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

namespace Layout

def basic (rs : List Row) :=
  rs.any productRow && (List.range 9).all fun i =>
    (codes rs).any fun r => r.contains i

def balanced (a b : ℕ) (s : Row) :=
  decide (s.k + a*s.l + b*s.g + a*b*s.z ≤ 1 ∧
    (s.k=0 → s.l=0 → s.g=0 → s.z=0 → s.i+a*s.r=s.j+b*s.y))

def copyTest (rs : List Row) (a b : ℕ) :=
  !(rs.all (balanced a b)) || rs.any fun e => two e &&
    decide (e.i+a*e.r ≤ 1 ∧ e.j+b*e.y ≤ 1)

def firstTest (rs : List Row) := basic rs &&
  copyTest rs 1 0 && copyTest rs 0 1

def middleTest (rs : List Row) := basic rs &&
  (rs.any fun e => solo e && (low e || rs.any doubleRow)) &&
  (rs.any fun q => between q && rs.any (companion q))

def lastTest (rs : List Row) := basic rs &&
  (rs.any fun e => Later.second e &&
    rs.any fun s => Later.third e 0 s && rs.any (Later.fourth e s))

def invalid (test : List Row → Bool) (p : Plate) := ∃ ws, exclude test ws p.active = true

theorem byParts {α : Type} {P : α → Prop} {l : List α} :
    List.Forall P l → ∀ x ∈ l, P x := by
  intro h x hx
  exact List.forall_iff_forall_mem.mp h x hx

end Layout
end DiceCrossing
