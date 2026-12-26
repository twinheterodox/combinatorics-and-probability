module
public import ArrowTime.Placed
@[expose] public section

/-! Conditions on child squares and the connecting corridors sufficient
to place the combined block, independently of its depth. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout.Route
variable {k l : ℕ} {I J : Type} (a : Route k J (I × Fin l)) (C : I → Panel l) (B : Box)

structure Bond : Prop where
  nest : Nest B C
  tips : ∀ i, a.tip i = (C i.1).port i.2
  start : a.top = B.corner.y + 10*a.u
  under : ∀ j, a.top+a.depth+1+a.u ≤ (C j).box.corner.y
  right : ∀ i j, a.left i + a.t ≤ (C j).box.corner.x
  space : ∀ i, B.corner.y + 11*a.u ≤ a.mid i
  gap : ∀ i j p, (C j).box.In p → a.mid i ≤ p.y → p.y < a.mid i + a.t → False
  entry : ∀ i j p, (C j).box.In p → a.Dip i p → i.1 = j
  columns : ApartAt a.u a.col

variable {a C B} [Encodable I] [Encodable J] [Fintype I] [Fintype J]

theorem Bond.avoids (b : a.Bond C B) (kid : ∀ i, Placed (C i) a.h a.t)
    (g : a.Turns) (le : a.t ≤ a.u) (j : I) : Avoids a.net C a.t j := by
  intro e he p o pin
  have dip (i : I × Fin l) (hp : a.Dip i p) : p.y < (C j).box.corner.y + 11*a.t := by
    have h := hp.2.2.2
    rw [toe,b.tips,(kid i.1).row,b.entry i j p pin hp] at h
    omega
  have below := (b.under j).trans pin.2.2.1
  rcases a.locate g he o with ⟨_,lt⟩|⟨i,d,ln,hp⟩|⟨i,ln,hp⟩
  · omega
  · cases d with
    | across =>
      change a.level i ≤ p.y ∧ p.y < a.level i+a.t at hp
      have hu : a.level i ≤ a.top+a.depth := Nat.add_le_add_left (a.lt i) _
      omega
    | trunk => exact (hp.2.not_ge ((b.right i j).trans pin.1)).elim
    | hall => exact (b.gap i j p pin hp.1 hp.2).elim
    | drop => exact ⟨.inl ln,dip i hp⟩
  · exact ⟨.inr ln,dip i hp⟩

def panel (a : Route k J (I × Fin l)) (C : I → Panel l) (B : Box) :=
  combine B a.net a.port C

theorem placed (b : a.Bond C B) (kid : ∀ i, Placed (C i) a.h a.t)
    (g : a.Turns) (m : a.Roomy B) (s : a.Spacing) :
    Placed (a.panel C B) (a.h+1) a.u := by
  have tips (i : Fin k) : B.In (a.port i).pix ∧ (a.port i).rank = a.h+1 := by
    refine ⟨?_,rank_fresh _ _ _ _⟩
    have r := a.xy (p := (a.port i).pix) (m.col (a.f i)) m.top
    exact r.pad (i := 0) (m.positive.trans_le m.le) (Pixel.near_self _ _)
  refine ⟨combine_inside b.nest kid (a.legal_net m) tips,
    combine_good b.nest kid (a.legal_net m) (a.clear g s) (b.avoids kid g m.le),
    ?_,?_,?_,fun _ => rfl,fun _ => b.start,?_,?_,?_⟩
  · intro e he p o
    rcases combine_mem.mp he with he|⟨i,hi⟩
    · exact (a.legal_net m e he).occupies o
    · exact b.nest.1 i _ ((kid i).confined e hi p o)
  · intro e he
    rcases combine_mem.mp he with he|⟨i,hi⟩
    · rcases a.mem.mp he with ⟨j,hj⟩|⟨i,d,hd⟩|⟨i,rfl⟩
      · rw [a.scan_lane hj]; decide
      · rw [a.track_lane hd]; exact d.limits.2.trans (by decide)
      · exact (by decide : (5 : Layer) < 7)
    · exact (kid i).reserve e hi
  · intro e he lane p o
    rcases combine_mem.mp he with he|⟨j,hj⟩
    · rcases a.locate g he o with ⟨eq,_⟩|⟨i,d,eq,hp⟩|⟨i,_,hp⟩
      · rw [eq] at lane; exact False.elim ((by decide : ¬ ((0 : Layer) = 4 ∨ (0 : Layer) = 5)) lane)
      · rw [eq] at lane
        have drop : d = .drop := by revert lane; cases d <;> decide
        subst d
        exact (b.space i).trans hp.2.2.1
      · exact (b.space i).trans hp.2.2.1
    · have under := (b.under j).trans ((kid j).confined e hj p o).2.2.1
      change B.corner.y + 11*a.u ≤ _
      rw [b.start] at under; omega
  · intro i
    exact (Nat.le_add_right _ _).trans (m.col (a.f i)).2
  · change B.corner.y + 11*a.u ≤ B.corner.y + B.height
    have h := m.top.2
    rw [b.start] at h; omega
  · intro i j hi hj
    exact a.f.injective (b.columns _ _ hi hj)

end ArrowTime.Layout.Route
