module
public import ArrowTime.TableSpace
@[expose] public section

/-! Four straight pieces lead from each child port to its horizontal
matrix row. The terminal equality connects the two levels of variables. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout

inductive Leg
| across | trunk | hall | drop
deriving DecidableEq

instance : Fintype Leg :=
  ⟨{.across,.trunk,.hall,.drop},by intro i; cases i <;> simp⟩

def Leg.lane : Leg → Layer
  | .across => 1
  | .trunk => 2
  | .hall => 3
  | .drop => 4

structure Route (k : ℕ) (J K : Type) extends Table k J K where
  left : K → ℕ
  right : ℕ
  mid : K → ℕ
  tip : K → Pin

namespace Route
variable {J K : Type} {k : ℕ} [Encodable J] [Encodable K] (a : Route k J K)

def toe (i : K) := (a.tip i).pix

structure Turns : Prop where
  start : ∀ i j, a.left i ≤ a.col j
  stop : ∀ j, a.col j ≤ a.right
  down : ∀ i, a.level i ≤ a.mid i
  side : ∀ i, a.left i ≤ (a.toe i).x
  reach : ∀ i, a.mid i ≤ (a.toe i).y

def path (i : K) : Leg → Ray
  | .across => ⟨false,⟨a.left i,a.level i⟩⟩
  | .trunk => ⟨true,⟨a.left i,a.level i⟩⟩
  | .hall => ⟨false,⟨a.left i,a.mid i⟩⟩
  | .drop => ⟨true,⟨(a.toe i).x,a.mid i⟩⟩

def length (i : K) : Leg → ℕ
  | .across => a.right - a.left i
  | .trunk => a.mid i - a.level i
  | .hall => (a.toe i).x - a.left i
  | .drop => (a.toe i).y - a.mid i

def track (i : K) (d : Leg) : Track := ⟨a.path i d,d.lane,a.t,a.length i d,a.wire i⟩
def link (i : K) : Line := ⟨a.toe i,5,a.t,[a.wire i (a.toe i),a.tip i],0⟩

def Routed (x : State) : Prop :=
  (∀ j, Solves (a.scan j).net x) ∧ (∀ i d, Solves (a.track i d).net x) ∧
    ∀ i, (a.link i).eval x = 0

theorem transport (g : a.Turns) {x : State} (ok : a.Routed x) (j : J) (i : K) :
    x (a.wire i (a.cross j i)) = x (a.tip i) := by
  have step (d : Leg) (n : ℕ) (hn : n ≤ a.length i d) :
      x (a.wire i ((a.path i d).atPos n)) =
        x (a.wire i ((a.path i d).atPos 0)) :=
    (a.track i d).constant (ok.2.1 i d) hn
  have c := step .across (a.col j - a.left i) (Nat.sub_le_sub_right (g.stop j) _)
  have b := step .trunk _ le_rfl
  have r := step .hall _ le_rfl
  have e := step .drop _ le_rfl
  simp only [path,Ray.atPos,length,Bool.false_eq_true,↓reduceIte,Nat.add_zero,
    Nat.add_sub_of_le (g.start i j),Nat.add_sub_of_le (g.down i),
    Nat.add_sub_of_le (g.side i),Nat.add_sub_of_le (g.reach i)] at c b r e
  exact c.trans (b.symm.trans (r.symm.trans (e.symm.trans
    ((Track.pair x _ _).mp (ok.2.2 i)))))

variable [Fintype J] [Fintype K]

def net := (univ.biUnion fun j => (a.scan j).net) ∪
  (univ.biUnion fun i => univ.biUnion fun d => (a.track i d).net) ∪
  univ.image a.link

theorem mem {e : Line} : e ∈ a.net ↔ (∃ j, e ∈ (a.scan j).net) ∨
    (∃ i d, e ∈ (a.track i d).net) ∨ ∃ i, a.link i = e := by
  simp [net]

theorem routed_iff (x : State) : Solves a.net x ↔ a.Routed x := by
  constructor
  · intro h
    exact ⟨fun j e he => h _ (a.mem.mpr (.inl ⟨j,he⟩)),
      fun i d e he => h _ (a.mem.mpr (.inr (.inl ⟨i,d,he⟩))),
      fun i => h _ (a.mem.mpr (.inr (.inr ⟨i,rfl⟩)))⟩
  · intro h e he
    rcases a.mem.mp he with ⟨j,hj⟩|⟨i,d,hd⟩|⟨i,rfl⟩
    · exact h.1 j _ hj
    · exact h.2.1 i d _ hd
    · exact h.2.2 i

theorem force (g : a.Turns) (x : State) (ok : Solves a.net x) :
    a.A.mulVec (fun i => x (a.tip i)) = Bank.pad a.f (a.input x) := by
  have h := (a.routed_iff x).mp ok
  exact a.toTable.force x _ (a.transport g h) h.1

theorem extend (below : ∀ i, (a.tip i).rank ≤ a.h) (x : State) (u : Bank.Word k)
    (eq : a.A.mulVec (fun i => x (a.tip i)) = Bank.pad a.f u) :
    ∃ y, a.input y = u ∧ Solves a.net y ∧ ∀ p : Pin, p.rank ≤ a.h → y p = x p := by
  obtain ⟨y,tip,wire,scan,low⟩ := a.toTable.extend x u _ eq
  refine ⟨y,tip,(a.routed_iff y).mpr ⟨scan,?_,?_⟩,low⟩
  · exact fun i d => (a.track i d).extend (wire i)
  · exact fun i => (Track.pair _ _ _).mpr ((wire i _).trans (low _ (below i)).symm)

end Route
end ArrowTime.Layout
