module
public import ArrowTime.Plan
@[expose] public section

/-! A horizontal corridor stays in its row of cells but above every
child square in that row. A descending line stays in just one cell. -/
noncomputable section
namespace ArrowTime.Layout.Plan
variable {n k l : ℕ} {J : Type} [Fintype J] {z : Plan n k l J} {C : Grid n → Panel l}

theorem corridor {i : Leads n l} {y : ℕ}
    (lo : (z.route C).mid i ≤ y) (hi : y < (z.route C).mid i + z.t) :
    z.cells.Band z.o.y i.1.2 y ∧ y < z.cells.start z.o.y i.1.2 + z.cells.gap := by
  have d := z.deck (C := C) i
  have le := z.le
  unfold Cells.Band Cells.pitch
  omega

theorem across (z : Plan n k l J) (C : Grid n → Panel l) :
    ApartAt z.u (z.route C).col := by
  intro i j a b
  change z.startX+spread z.u i < z.startX+spread z.u j+z.u at a
  change z.startX+spread z.u j < z.startX+spread z.u i+z.u at b
  exact spread_sep z.u i j (by omega) (by omega)

variable (r : z.Ready C)
include r

theorem descent {i : Leads n l} {p : Pixel} (e : (z.route C).Dip i p) :
    z.cells.Band z.o.x i.1.1 p.x ∧ z.cells.Band z.o.y i.1.2 p.y := by
  have f := foot r i
  have d := (z.deck (C := C) i).1
  change _ ≤ _ ∧ p.x < _ + z.t ∧ _ ≤ _ ∧ p.y < _ + z.t at e
  unfold Cells.Band
  omega

theorem same_cell {i j : Leads n l} {p : Pixel}
    (x : (z.route C).Dip i p) (y : (z.route C).Dip j p) : i = j := by
  have u := descent r x
  have v := descent r y
  have ij : i.1 = j.1 := Prod.ext (z.cells.unique u.1 v.1) (z.cells.unique u.2 v.2)
  obtain ⟨i,b⟩ := i
  obtain ⟨j,c⟩ := j
  change i = j at ij
  subst j
  exact Prod.ext rfl ((r.placed i).sep b c (x.1.trans_lt y.2.1) (y.1.trans_lt x.2.1))

theorem spacing : (z.route C).Spacing := by
  have le := z.le
  refine ⟨?_,?_,?_,?_,fun _ _ _ => same_cell r⟩
  · intro i j a b
    exact z.across C i j (a.trans_le (Nat.add_le_add_left le _))
      (b.trans_le (Nat.add_le_add_left le _))
  · intro i j a b
    change z.o.y+10*z.u+(spread z.u i+1) < z.o.y+10*z.u+(spread z.u j+1)+z.t at a
    change z.o.y+10*z.u+(spread z.u j+1) < z.o.y+10*z.u+(spread z.u i+1)+z.t at b
    exact spread_sep z.u i j (by omega) (by omega)
  · intro i j a b
    simp only [route] at a b
    exact spread_sep z.u i j (by omega) (by omega)
  · intro i j a b
    change (z.route C).mid i < (z.route C).mid j + z.t at a
    change (z.route C).mid j < (z.route C).mid i + z.t at b
    let y := max ((z.route C).mid i) ((z.route C).mid j)
    have eq := z.cells.unique (corridor (i := i) (y := y) (le_max_left _ _)
      (by unfold y; have := z.ht; omega)).1 (corridor (i := j) (le_max_right _ _)
      (by have := z.ht; omega)).1
    simp only [route,Cells.cell,eq] at a b
    exact spread_sep z.u i j (by omega) (by omega)

theorem bond : (z.route C).Bond C z.cells.box := by
  have le := z.le
  have pos := z.pos
  refine ⟨z.cells.nest r.boxes,fun _ => rfl,rfl,?_,?_,?_,?_,?_,z.across C⟩
  · intro i
    rw [r.boxes]
    change z.o.y+10*z.u+z.D+1+z.u ≤ z.cells.start z.o.y i.2 + z.cells.gap
    rw [z.gap]
    have lo := (z.cells.limits z.o.y i.2).1
    omega
  · intro i j
    rw [r.boxes]
    change (z.route C).left i+z.t ≤ z.cells.start z.o.x j.1+z.cells.gap
    have a := (z.ledge (C := C) i).2
    have lo := (z.cells.limits z.o.x j.1).1
    rw [z.gap]
    unfold startX at a
    omega
  · intro i
    change z.o.y+11*z.u ≤ _
    have lo := (z.cells.limits z.o.y i.1.2).1
    have d := (z.deck (C := C) i).1
    omega
  · intro i j p inside lo hi
    rw [r.boxes] at inside
    obtain ⟨band,lt⟩ := corridor lo hi
    have eq := z.cells.unique band (z.cells.bands inside).2
    rw [eq] at lt
    exact lt.not_ge inside.2.2.1
  · intro i j p inside dip
    rw [r.boxes] at inside
    have x := descent r dip
    have y := z.cells.bands inside
    exact Prod.ext (z.cells.unique x.1 y.1) (z.cells.unique x.2 y.2)

end ArrowTime.Layout.Plan
