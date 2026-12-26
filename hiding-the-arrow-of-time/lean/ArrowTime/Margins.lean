module
public import ArrowTime.Route
@[expose] public section

/-! Padding the endpoints of each piece also pads the straight run
between them. This bounds the space used by the whole set of equations. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout

def Margin (c s t u x : ℕ) : Prop := c+(2+4*t) ≤ x ∧ x+u+(2+4*t) ≤ c+s

theorem Margin.between {c s t u x y i : ℕ} (lo : Margin c s t u x)
    (hi : Margin c s t u y) (le : x+i ≤ y) : Margin c s t u (x+i) := by
  unfold Margin at *
  omega

theorem Margin.run {c s t u x y i : ℕ} (lo : Margin c s t u x)
    (hi : Margin c s t u y) (le : i < y-x) : Margin c s t u (x+i) :=
  lo.between hi (by omega)

namespace Route
variable {J K : Type} {k : ℕ} {B : Box} (a : Route k J K)

abbrev X (B : Box) := Margin B.corner.x B.width a.t a.u
abbrev Y (B : Box) := Margin B.corner.y B.height a.t a.u

structure Roomy (B : Box) : Prop where
  positive : 0 < a.t
  le : a.t ≤ a.u
  col : ∀ j, a.X B (a.col j)
  top : a.Y B a.top
  bottom : a.Y B (a.top+a.depth)
  trunk : ∀ i, a.X B (a.left i)
  endRow : a.X B a.right
  hall : ∀ i, a.Y B (a.mid i)
  tipX : ∀ i, a.X B (a.toe i).x
  tipY : ∀ i, a.Y B (a.toe i).y
  cap : ∀ i, (a.tip i).cap = a.t
  low : ∀ i, (a.tip i).rank ≤ a.h

theorem xy {p : Pixel} (x : a.X B p.x) (y : a.Y B p.y) : Room B a.t a.u p :=
  ⟨x.1,x.2,y⟩

theorem Roomy.shelf {a : Route k J K} (m : a.Roomy B) (i : K) :
    a.Y B (a.level i) := m.top.between m.bottom (Nat.add_le_add_left (a.lt i) _)

theorem track_room (m : a.Roomy B) (i : K) (d : Leg) (n : ℕ) (hn : n < a.length i d) :
    Room B a.t a.u ((a.path i d).atPos n) := by
  cases d with
  | across => exact a.xy ((m.trunk i).run m.endRow hn) (m.shelf i)
  | trunk => exact a.xy (m.trunk i) ((m.shelf i).run (m.hall i) hn)
  | hall => exact a.xy ((m.trunk i).run (m.tipX i) hn) (m.hall i)
  | drop => exact a.xy (m.tipX i) ((m.hall i).run (m.tipY i) hn)

variable [Encodable J] [Encodable K] [Fintype J] [Fintype K]

theorem legal_net (m : a.Roomy B) : ∀ e ∈ a.net, Legal B (a.h+1) a.t e := by
  intro e he
  rcases a.mem.mp he with ⟨j,hj⟩|⟨i,d,hd⟩|⟨i,rfl⟩
  · apply a.toTable.legal_scan m.positive m.le j _ _ hj
    exact fun n hn => a.xy (m.col j) (m.top.between m.bottom (Nat.add_le_add_left hn _))
  · apply (a.track i d).legal_rows m.positive m.le rfl (a.track_room m i d) _ _ hd
    exact fun _ => ⟨rfl,rfl,rank_fresh _ _ _ _⟩
  · apply legal m.positive m.le rfl (a.xy (m.tipX i) (m.tipY i)) (by simp [link])
    intro p hp
    simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact ⟨Pixel.near_self _ _,le_rfl,m.le,(rank_fresh _ _ _ _).le⟩
    · exact ⟨Pixel.near_self _ _,(m.cap i).ge,(m.cap i).trans_le m.le,
        (m.low i).trans (Nat.le_succ _)⟩

end Route
end ArrowTime.Layout
