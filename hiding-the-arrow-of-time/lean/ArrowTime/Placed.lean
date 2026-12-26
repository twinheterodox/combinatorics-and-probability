module
public import ArrowTime.Margins
public import ArrowTime.Passage
@[expose] public section

/-! Geometry invariant at a block boundary. The two lanes for descending
connections are available down to the top ports. The last lane is reserved
for the final horizontal connection. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout

variable {k l h u : ℕ} {I : Type} [Fintype I]

structure Placed (P : Panel k) (h u : ℕ)  : Prop extends Inside P h, Good P.net where
  confined : ∀ e ∈ P.net, ∀ p, Occupies e p → P.box.In p
  reserve : ∀ e ∈ P.net, e.lane < 7
  gate : ∀ e ∈ P.net, (e.lane = 4 ∨ e.lane = 5) → ∀ p, Occupies e p →
    P.box.corner.y + 11*u ≤ p.y
  cap : ∀ i, (P.port i).cap = u
  row : ∀ i, (P.port i).pix.y = P.box.corner.y + 10*u
  roomX : ∀ i, (P.port i).pix.x + u ≤ P.box.corner.x + P.box.width
  roomY : P.box.corner.y + 11*u ≤ P.box.corner.y + P.box.height
  sep : ApartAt u (fun i => (P.port i).pix.x)

def combine (B : Box) (N : Net) (port : Fin k → Pin) (C : I → Panel l) : Panel k :=
  ⟨B,N ∪ univ.biUnion fun i => (C i).net,port⟩

variable {B : Box} {N : Net} {port : Fin k → Pin} {C : I → Panel l}

theorem combine_mem {e : Line} : e ∈ (combine B N port C).net ↔
    e ∈ N ∨ ∃ i, e ∈ (C i).net := by simp [combine]

theorem combine_child (B : Box) (N : Net) (port : Fin k → Pin) (C : I → Panel l) (i : I) :
    (C i).net ⊆ (combine B N port C).net :=
  fun _ he => combine_mem.mpr (.inr ⟨i,he⟩)

def Avoids (N : Net) (C : I → Panel l) (t : ℕ) (i : I) : Prop :=
  ∀ e ∈ N, ∀ p, Occupies e p → (C i).box.In p →
    (e.lane = 4 ∨ e.lane = 5) ∧ p.y < (C i).box.corner.y + 11*t

theorem combine_good {t : ℕ} (nest : Nest B C) (kid : ∀ i, Placed (C i) h t)
    (legal : ∀ e ∈ N, Legal B (h+1) t e) (clear : Clear N)
    (sep : ∀ i, Avoids N C t i) : Good (combine B N port C).net := by
  have no (i : I) (e f : Line) (he : e ∈ N) (hf : f ∈ (C i).net)
      (eq : e.lane = f.lane) (p : Pixel) (oe : Occupies e p) (of' : Occupies f p) : False := by
    obtain ⟨ln,lt⟩ := sep i e he p oe ((kid i).confined f hf p of')
    rw [eq] at ln
    exact lt.not_ge ((kid i).gate f hf ln p of')
  constructor
  · intro e he
    rcases combine_mem.mp he with he|⟨i,hi⟩
    · exact (legal _ he).valid
    · exact (kid i).valid _ hi
  · intro e he f hf eq p oe of'
    rcases combine_mem.mp he with he|⟨i,hi⟩ <;> rcases combine_mem.mp hf with hf|⟨j,hj⟩
    · exact clear _ he _ hf eq p oe of'
    · exact (no j _ _ he hj eq p oe of').elim
    · exact (no i _ _ hf hi eq.symm p of' oe).elim
    · have ij := nest.2 i j p ((kid i).confined e hi p oe) ((kid j).confined f hj p of')
      subst j
      exact (kid i).clear _ hi _ hj eq p oe of'

theorem combine_inside {t : ℕ} (nest : Nest B C) (kid : ∀ i, Placed (C i) h t)
    (legal : ∀ e ∈ N, Legal B (h+1) t e)
    (tips : ∀ j, B.In (port j).pix ∧ (port j).rank = h+1) :
    Inside (combine B N port C) (h+1) := by
  refine ⟨?_,?_,tips⟩
  · intro e he
    rcases combine_mem.mp he with he|⟨i,hi⟩
    · exact (legal _ he).center
    · exact nest.1 i _ ((kid i).site _ hi)
  · intro e he p hp
    rcases combine_mem.mp he with he|⟨i,hi⟩
    · exact (legal _ he).pin p hp
    · have d := (kid i).pins _ hi p hp
      exact ⟨nest.1 i _ d.1,d.2.trans (Nat.le_succ _)⟩

end ArrowTime.Layout
