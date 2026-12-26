module
public import ArrowTime.PlanRoom
public import ArrowTime.PlanSpace
public import ArrowTime.Foundation
@[expose] public section

/-! A uniform branching operation with explicit dimensions, hidden
budget and error charge. No correctness assumption on a circuit remains. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout

def nextSize (n a l s u : ℕ) :=
  side n s (border (n*n*l) ((2*a+2)*l) u)

def nextBudget (n a m : ℕ) := (n*n + 1 - (2*a+2))*m

set_option maxHeartbeats 1000000 in
theorem grow {n a k l s t u h m : ℕ} {σ b c : ℝ}
    (ht : 0 < t) (le : t ≤ u) (hl : 0 < l) (ports : k ≤ 2*l)
    (points : n*n ≤ 2^l) (hs : 0 ≤ σ) (hb : 0 ≤ b)
    (pay : cost (nextSize n a l s u) t σ + 2^(n*n)*b^a ≤ c)
    (child : Block l h t m s σ b) :
    Block k (h+1) u (nextBudget n a m) (nextSize n a l s u) σ c := by
  intro o
  obtain ⟨A,f,bank⟩ := Bank.available (I := Grid n) (2*a) hl ports (by simpa [Grid])
  let z : Plan n k l (Bank.Rows (2*a) l) := ⟨o,h,s,t,u,ht,le,A,f⟩
  choose C boxes ok flex dec using fun i : Grid n => child (z.cells.base i)
  have r : z.Ready C := ⟨boxes,ok⟩
  let g := z.route C
  have size : z.cells.size = nextSize n a l s u := by
    simp only [Cells.size,Cells.pitch,Plan.cells,Leads,Grid,Bank.Rows,
      Fintype.card_prod,Fintype.card_fin,nextSize,side,z]
  have bound : Fintype.card (Grid n) = n*n := by simp [Grid]
  have incl (i : Grid n) : (C i).net ⊆ (g.panel C z.cells.box).net :=
    combine_child _ _ _ _ i
  have ins (i : Grid n) : Inside (C i) h := (ok i).toInside
  have nest := z.cells.nest r.boxes
  refine ⟨g.panel C z.cells.box,?_,Route.placed (Plan.bond r) ok
    (Plan.turns r) (Plan.roomy r) (Plan.spacing r),?_,?_⟩
  · exact congrArg (square o) size
  · rw [nextBudget,← bound]
    apply flex_step _ C g.net bank nest ins (Finset.Subset.refl _) _ flex
    exact g.extend (fun i => ((ok i.1).tip i.2).2.le)
  · refine resolve_step _ C g.net (t := t) bank hs hb ?_ nest
      subset_union_left incl ?_ (g.force (Plan.turns r)) dec
    · change cost z.cells.size t σ + 2^Fintype.card (Grid n)*b^a ≤ c
      rwa [size,bound]
    · exact fun e he => (g.legal_net (Plan.roomy r) e he).pad

end ArrowTime.Layout
