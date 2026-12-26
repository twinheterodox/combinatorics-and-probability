module
public import ArrowTime.Row
@[expose] public section

/-! One horizontal running sum tests the parity of the root ports.
Its carries are fresh and its equations all occupy the reserved lane. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Layout.Row
variable {q k h s t m : ℕ} {σ b : ℝ} (a : Row q k h s t)

def net := a.scan.net ∪ univ.biUnion fun i => (a.child i).net

theorem mem {e : Line} : e ∈ a.net ↔ e ∈ a.scan.net ∨ ∃ i, e ∈ (a.child i).net := by
  simp [net]

theorem inhabited : a.net.Nonempty := by
  exact ⟨a.scan.row 0, a.mem.mpr (.inl (mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩))⟩

theorem lane {e : Line} (he : e ∈ a.scan.net) : e.lane = 7 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp he; rfl

theorem good : Good a.net := by
  constructor
  · intro e he
    rcases a.mem.mp he with he|⟨i,hi⟩
    · exact (a.legal_scan e he).valid
    · exact (a.placed i).valid _ hi
  · intro e he f hf eq p oe of'
    rcases a.mem.mp he with he|⟨i,hi⟩ <;> rcases a.mem.mp hf with hf|⟨j,hj⟩
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp he
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
      exact a.scan.strip.eq (mem_range.mp hu) (mem_range.mp hv) oe of'
    · exact (((a.placed j).reserve _ hj).ne (eq.symm.trans (a.lane he))).elim
    · exact (((a.placed i).reserve _ hi).ne (eq.trans (a.lane hf))).elim
    · have ij := a.nest.2 i j p ((a.placed i).confined e hi p oe)
        ((a.placed j).confined f hj p of')
      subst j
      exact (a.placed i).clear _ hi _ hj eq p oe of'

theorem confined (e : Line) (he : e ∈ a.net) (p : Pixel) (o : Occupies e p) :
    (film q s t).In p := by
  rcases a.mem.mp he with he|⟨i,hi⟩
  · exact (a.legal_scan _ he).occupies o
  · exact a.nest.1 i p ((a.placed i).confined e hi p o)

theorem balance (x : State) :
    a.scan.partialSum x (a.scan.last+1) = ∑ i, readPort (a.child i) x a.first := by
  rw [a.scan.sum_eq (l := []) (w := fun i => [a.tap i]) rfl a.lt]
  simp [readPort,tap,valList]

theorem follow {x y : State} (low : ∀ p : Pin, p.rank ≤ h → y p = x p) (n : ℕ) :
    a.scan.signal y n = a.scan.signal x n := by
  cases n with
  | zero => rfl
  | succ n =>
    change valList y (seats a.slots (fun i => [a.tap i]) n) = valList x _
    apply seat_cases (P := fun _ l => valList y l = valList x l)
    · intro; rfl
    · intro i
      simp [valList,tap,low _ ((a.placed i).tip a.first).2.le]

theorem hide (flex : ∀ i, Flex (a.child i) m) : Hides a.net (q*m) := by
  rw [show q*m = Fintype.card (Fin q)*m by simp]
  apply close_hide a.nest (fun i => (a.placed i).toInside) flex
    (N := a.scan.net) (Finset.Subset.refl _)
  intro i x eq
  let v (n : ℕ) := (1 : Bit) + a.scan.partialSum x n
  let y := write (h+1) v x
  have low (p : Pin) (le : p.rank ≤ h) : y p = x p :=
    read_lower _ _ _ _ (Nat.lt_succ_of_le le)
  refine ⟨y,a.scan.extend_from (x := x) ?_ (a.follow low) ?_,low⟩
  · rw [balance]
    rw [sum_eq_single i]
    · simp [eq,scan]
    · intro j _ ne; simp [eq,ne]
    · simp
  · intro j _ _
    exact read_fresh _ _ _ _ _ _

theorem reject (hs : 0 ≤ σ) (dec : ∀ i, Resolves (a.child i) σ b) :
    Reject a.net σ (levy (film q s t) σ t + q*b) := by
  intro inst g
  refine close_dec (S := a.net) hs (N := a.scan.net) subset_union_left
    (fun i _ he => a.mem.mpr (.inr ⟨i,he⟩))
    (fun e he => (a.legal_scan _ he).pad) dec (by simp) ?_ g
  intro x ok eq
  have no := a.scan.force ok
  rw [balance] at no
  simp [eq,scan] at no

end ArrowTime.Layout.Row
