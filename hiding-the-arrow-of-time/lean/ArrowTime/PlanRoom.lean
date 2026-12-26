module
public import ArrowTime.Plan
@[expose] public section

/-! Room for all parallel copies, including the comparison next to
the widest use of each variable. -/
noncomputable section
namespace ArrowTime.Layout.Plan
variable {n k l : ℕ} {J : Type} [Fintype J] (z : Plan n k l J)

theorem margin {c x : ℕ} (lo : c + 10*z.u ≤ x)
    (hi : x ≤ c + n*z.cells.pitch + z.cells.gap - 10*z.u) :
    Margin c z.cells.size z.t z.u x := by
  have le := z.le
  have pos := z.pos
  have gap := z.gap
  unfold Margin Cells.size
  omega

theorem early {c x : ℕ} (lo : c + 10*z.u ≤ x)
    (hi : x ≤ c+10*z.u+z.D+z.W) : Margin c z.cells.size z.t z.u x := by
  apply z.margin lo
  rw [z.gap]
  omega

theorem cell_margin {c x : ℕ} (j : Fin n)
    (lo : z.cells.start c j + 10*z.u ≤ x)
    (hi : x ≤ z.cells.start c j + z.cells.pitch) : Margin c z.cells.size z.t z.u x := by
  obtain ⟨a,b⟩ := z.cells.limits c j
  have gap := z.gap
  exact z.margin (by omega) (by omega)

variable {z} {C : Grid n → Panel l}

theorem roomy (r : z.Ready C) : (z.route C).Roomy z.cells.box := by
  refine ⟨z.ht,z.le,?_,z.early le_rfl ((Nat.le_add_right _ z.D).trans (Nat.le_add_right _ z.W)),z.early (Nat.le_add_right _ _)
    (Nat.le_add_right _ _),?_,z.early ((Nat.le_add_right _ z.D).trans (Nat.le_add_right _ z.W)) le_rfl,?_,?_,?_,fun i => (r.placed i.1).cap i.2,
      fun i => ((r.placed i.1).tip i.2).2.le⟩
  · intro j
    have c := z.column (C := C) j
    unfold startX at c
    exact z.early (c := z.o.x) (x := (z.route C).col j) (by omega) (by omega)
  · intro i
    have a := z.ledge (C := C) i
    unfold startX at a
    exact z.early (c := z.o.x) a.1 (by omega)
  · intro i
    have a := z.deck (C := C) i
    have e : z.cells.gap ≤ z.cells.pitch := Nat.le_add_right _ _
    exact z.cell_margin (c := z.o.y) (x := (z.route C).mid i) i.1.2 (by omega) (by omega)
  · intro i
    have a := foot r i
    have b := z.gap
    exact z.cell_margin (c := z.o.x) (x := ((z.route C).toe i).x) i.1.1 (by omega) (by omega)
  · intro i
    have a := foot r i
    have b := z.gap
    exact z.cell_margin (c := z.o.y) (x := ((z.route C).toe i).y) i.1.2 (by omega) (by omega)

end ArrowTime.Layout.Plan
