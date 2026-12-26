module
public import ArrowTime.Viewer
@[expose] public section

/-! A path determines a fixed set of queried sites in each frame. Membership
in its transcript event is precisely agreement there, including repeated reads.
This reduces arbitrary finite adaptive transcripts to fixed schedules. -/

noncomputable section
open Finset
open scoped Classical
namespace ArrowTime

variable {w L k t : ℕ}

namespace Query

def sites : Query (Site w L) → Frame w L → Finset (Site w L)
  | .stop, _ => ∅
  | .ask i next, x => insert i ((next (x i)).sites x)

theorem card_sites (q : Query (Site w L)) (x : Frame w L) :
    (q.sites x).card ≤ q.depth := by
  induction q with
  | stop => simp [sites, depth]
  | ask i next ih =>
    rw [sites, depth]
    apply le_trans (card_insert_le _ _)
    rw [Nat.add_comm _ 1]
    apply Nat.add_le_add_left
    apply le_trans (ih (x i))
    cases x i
    · exact le_max_right _ _
    · exact le_max_left _ _

theorem run_eq_iff (q : Query (Site w L)) (x y : Frame w L) :
    q.run x = q.run y ↔ Agrees (q.sites x) x y := by
  induction q with
  | stop => simp [run, sites, Agrees]
  | ask i next ih =>
    have insert_iff (S : Finset (Site w L)) :
        Agrees (insert i S) x y ↔ x i = y i ∧ Agrees S x y := by
      simp only [Agrees, Finset.forall_mem_insert]
    simp only [run, sites, List.cons.injEq, Prod.mk.injEq, true_and, insert_iff]
    by_cases e : x i = y i
    · rw [e, ih]
    · simp [e]

end Query

theorem transcript_schedule (v : Viewer w L) (budget : ∀ h, (v h).depth ≤ k)
    (h : History w L) (f : Fin t → Frame w L) :
    ∃ S : Fin t → Finset (Site w L), (∀ i, (S i).card ≤ k) ∧
      ∀ g : Fin t → Frame w L,
        transcript v (List.ofFn f) h = transcript v (List.ofFn g) h ↔
          ∀ i, Agrees (S i) (f i) (g i) := by
  induction t generalizing h with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, by simp [transcript]⟩
  | succ t ih =>
    obtain ⟨S, sizes, same⟩ :=
      ih (h ++ [(v h).run (f 0)]) (fun i => f i.succ)
    refine ⟨Fin.cons ((v h).sites (f 0)) S, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ((v h).card_sites (f 0)).trans (budget h)
      · simpa using sizes j
    · intro g
      rw [List.ofFn_succ, List.ofFn_succ]
      simp only [transcript, List.cons.injEq, Fin.forall_fin_succ, Fin.cons_zero,
        Fin.cons_succ]
      by_cases e : (v h).run (f 0) = (v h).run (g 0)
      · rw [← e, same, ← Query.run_eq_iff, ← e]
      · simp only [← Query.run_eq_iff, e, false_and]

/-- Matching weights on every fiber implies matching weights for all
events. Only the domain needs to be finite. -/
theorem event_of_fibers {X Y : Type} [Fintype X] [DecidableEq Y] (out : X → Y)
    (a b : X → ℝ)
    (fibers : ∀ x, (∑ y, if out x = out y then a y else 0) =
      ∑ y, if out x = out y then b y else 0) (event : Y → Bool) :
    (∑ x, if event (out x) then a x else 0) =
    (∑ x, if event (out x) then b x else 0) := by
  have partition (m : X → ℝ) : (∑ x, if event (out x) then m x else 0) =
      ∑ z ∈ univ.image out, ∑ x, if z = out x then
        (if event z then m x else 0) else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have mem : out x ∈ univ.image out := mem_image_of_mem _ (mem_univ x)
    simp [mem]
  rw [partition a, partition b]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨x, _, rfl⟩ := mem_image.mp hz
  by_cases e : event (out x) = true
  · simpa only [e, ↓reduceIte] using fibers x
  · simp [e]

variable {π : Frame w L → ℝ} {P : Frame w L → Frame w L → ℝ}

/-- For each fixed schedule and prescribed pattern, compare its two masses. -/
def ScheduleBlind (π : Frame w L → ℝ) (P : Frame w L → Frame w L → ℝ) (k : ℕ) : Prop :=
  ∀ (t : ℕ) (S : Fin t → Finset (Site w L)), (∀ i, (S i).card ≤ k) →
    ∀ f : Fin t → Frame w L,
      (∑ g : Fin t → Frame w L, if ∀ i, Agrees (S i) (f i) (g i) then
         pathWeight π P (List.ofFn g) else 0) =
      (∑ g : Fin t → Frame w L, if ∀ i, Agrees (S i) (f i) (g i) then
         pathWeight π P (List.ofFn g).reverse else 0)

theorem ScheduleBlind.adaptive (fixed : ScheduleBlind π P k) : Blind π P k := by
  intro t v budget event
  apply event_of_fibers (fun f : Fin t → Frame w L => transcript v (List.ofFn f) [])
    (fun f => pathWeight π P (List.ofFn f)) (fun f => pathWeight π P (List.ofFn f).reverse)
  intro f
  obtain ⟨S, sizes, same⟩ := transcript_schedule v budget [] f
  simp only [same]
  exact fixed t S sizes f

end ArrowTime
