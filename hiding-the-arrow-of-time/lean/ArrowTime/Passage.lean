module
public import ArrowTime.Route
@[expose] public section

/-! Characterize the space occupied by each kind of equation. Wire
segments ending at a child and terminal equations use distinct lanes. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout

theorem Leg.lane_inj : Function.Injective Leg.lane := by intro i j; cases i <;> cases j <;> decide
theorem Leg.limits (d : Leg) : 0 < d.lane ∧ d.lane < 5 := by cases d <;> decide

namespace Route
variable {J K : Type} {k : ℕ} [Encodable J] [Encodable K] (a : Route k J K)

def Dip (i : K) (p : Pixel) :=
  (a.toe i).x ≤ p.x ∧ p.x < (a.toe i).x + a.t ∧
  a.mid i ≤ p.y ∧ p.y < (a.toe i).y + a.t

structure Spacing : Prop where
  column : ApartAt a.t a.col
  matrix : ApartAt a.t a.level
  shaft : ApartAt a.t a.left
  bridge : ApartAt a.t a.mid
  exit : ∀ i j p, a.Dip i p → a.Dip j p → i = j

def LaneAt (i : K) (p : Pixel) : Leg → Prop
  | .across => a.level i ≤ p.y ∧ p.y < a.level i + a.t
  | .trunk => a.left i ≤ p.x ∧ p.x < a.left i + a.t
  | .hall => a.mid i ≤ p.y ∧ p.y < a.mid i + a.t
  | .drop => a.Dip i p

theorem leg_at (g : a.Turns) {i : K} {d : Leg} {e : Line} {p : Pixel}
    (he : e ∈ (a.track i d).net) (o : Occupies e p) : a.LaneAt i p d := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp he
  have r := Ray.bounds ((a.track i d).strip.hit (mem_range.mp hn) o)
  have le := g.reach i
  cases d <;> simp only [track,length,path,Ray.cross,Ray.along,LaneAt,
    Bool.false_eq_true,↓reduceIte,Dip] at r ⊢ <;> omega

theorem tip_at (g : a.Turns) {i : K} {p : Pixel} (o : Occupies (a.link i) p) :
    a.Dip i p := by
  obtain ⟨n,hn,rfl⟩ := o
  have le := g.reach i
  simp only [link,Dip,Pixel.move] at *
  omega

omit [Encodable J] [Encodable K] in
theorem same (s : a.Spacing) {i j : K} {p : Pixel} {d : Leg}
    (u : a.LaneAt i p d) (v : a.LaneAt j p d) : i = j := by
  cases d with
  | across => exact s.matrix i j (u.1.trans_lt v.2) (v.1.trans_lt u.2)
  | trunk => exact s.shaft i j (u.1.trans_lt v.2) (v.1.trans_lt u.2)
  | hall => exact s.bridge i j (u.1.trans_lt v.2) (v.1.trans_lt u.2)
  | drop => exact s.exit i j p u v

theorem scan_lane {j : J} {e : Line} (he : e ∈ (a.scan j).net) : e.lane = 0 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp he; rfl

theorem track_lane {i : K} {d : Leg} {e : Line}
    (he : e ∈ (a.track i d).net) : e.lane = d.lane := by
  obtain ⟨n,_,rfl⟩ := mem_image.mp he; rfl

variable [Fintype J] [Fintype K]

theorem clear (g : a.Turns) (s : a.Spacing) : Clear a.net := by
  intro e he f hf lane p oe of'
  rcases a.mem.mp he with ⟨i,hi⟩|⟨i,d,hi⟩|⟨i,rfl⟩ <;>
    rcases a.mem.mp hf with ⟨j,hj⟩|⟨j,b,hj⟩|⟨j,rfl⟩
  · exact a.toTable.scan_clear s.column hi hj oe of'
  · exact False.elim (b.limits.1.ne ((a.scan_lane hi).symm.trans (lane.trans (a.track_lane hj))))
  · exact False.elim ((by decide : (0 : Layer) ≠ 5) ((a.scan_lane hi).symm.trans lane))
  · exact False.elim (d.limits.1.ne ((a.scan_lane hj).symm.trans (lane.symm.trans (a.track_lane hi))))
  · have dd := Leg.lane_inj ((a.track_lane hi).symm.trans (lane.trans (a.track_lane hj)))
    subst b
    have eq := a.same s (a.leg_at g hi oe) (a.leg_at g hj of')
    subst j
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
    exact (a.track i d).strip.eq (mem_range.mp hn) (mem_range.mp hm) oe of'
  · exact False.elim (d.limits.2.ne ((a.track_lane hi).symm.trans lane))
  · exact False.elim ((by decide : (0 : Layer) ≠ 5) ((a.scan_lane hj).symm.trans lane.symm))
  · exact False.elim (b.limits.2.ne ((a.track_lane hj).symm.trans lane.symm))
  · exact congrArg a.link (s.exit i j p (a.tip_at g oe) (a.tip_at g of'))

theorem locate (g : a.Turns) {e : Line} {p : Pixel} (he : e ∈ a.net) (o : Occupies e p) :
    (e.lane = 0 ∧ p.y < a.top+a.depth+1+a.t) ∨
    (∃ i d, e.lane = d.lane ∧ a.LaneAt i p d) ∨
    (∃ i, e.lane = 5 ∧ a.Dip i p) := by
  rcases a.mem.mp he with ⟨j,hj⟩|⟨i,d,hd⟩|⟨i,rfl⟩
  · refine .inl ⟨a.scan_lane hj,?_⟩
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    have h := (Ray.bounds ((a.scan j).strip.hit (mem_range.mp hn) o)).2.2.2
    change p.y < a.top + (a.depth+1) + a.t at h
    omega
  · exact .inr (.inl ⟨i,d,a.track_lane hd,a.leg_at g hd o⟩)
  · exact .inr (.inr ⟨i,rfl,a.tip_at g o⟩)

end Route
end ArrowTime.Layout
