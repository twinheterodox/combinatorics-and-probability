module
public import ArrowTime.Seeds
@[expose] public section

/-! A viewer branches on every answer and may stop reading a frame early.
A private random tape selects a deterministic viewer for the entire recording. -/

noncomputable section
open Finset
namespace ArrowTime

inductive Query (I : Type) where
  | stop
  | ask (site : I) (next : Bool → Query I)

namespace Query
variable {I : Type}

def depth : Query I → ℕ
  | .stop => 0
  | .ask _ next => 1 + max (next true).depth (next false).depth

def run : Query I → (I → Bool) → List (I × Bool)
  | .stop, _ => []
  | .ask i next, x => (i, x i) :: (next (x i)).run x

def fixed : List I → Query I
  | [] => .stop
  | i :: is => .ask i (fun _ => fixed is)

theorem fixed_depth (is : List I) : (fixed is).depth = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [fixed, depth, ih, Nat.add_comm]

theorem fixed_run (is : List I) (x : I → Bool) :
    (fixed is).run x = is.map fun i => (i, x i) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [fixed, run, ih]

end Query

abbrev History (w L : ℕ) := List (List (Site w L × Bool))
abbrev Viewer (w L : ℕ) := History w L → Query (Site w L)

variable {w L k : ℕ}

def transcript (v : Viewer w L) : List (Frame w L) → History w L → History w L
  | [], _ => []
  | x :: xs, h =>
    let answers := (v h).run x
    answers :: transcript v xs (h ++ [answers])

def pathWeight (π : Frame w L → ℝ) (P : Frame w L → Frame w L → ℝ) :
    List (Frame w L) → ℝ
  | [] => 1
  | x :: xs => π x * pathWeight (P x) P xs

/-- Equality for all events in the complete adaptive transcript, at every finite duration. -/
def Blind (π : Frame w L → ℝ) (P : Frame w L → Frame w L → ℝ) (k : ℕ) : Prop :=
  ∀ (t : ℕ) (v : Viewer w L), (∀ h, (v h).depth ≤ k) → ∀ event : History w L → Bool,
    (∑ f : Fin t → Frame w L, if event (transcript v (List.ofFn f) []) then
      pathWeight π P (List.ofFn f) else 0) =
    (∑ f : Fin t → Frame w L, if event (transcript v (List.ofFn f) []) then
      pathWeight π P (List.ofFn f).reverse else 0)

variable {π : Frame w L → ℝ} {P : Frame w L → Frame w L → ℝ}

/-- Equality survives mixing over any independent private tape, even with the
event depending on that tape. Neither finite support nor fresh viewer coins are needed. -/
theorem Blind.randomized (blind : Blind π P k) {R : Type} [MeasurableSpace R]
    (ν : MeasureTheory.Measure R) (v : R → Viewer w L)
    (budget : ∀ u h, (v u h).depth ≤ k) (t : ℕ) (event : R → History w L → Bool) :
    (∫ u, (∑ f : Fin t → Frame w L, if event u (transcript (v u) (List.ofFn f) []) then
      pathWeight π P (List.ofFn f) else 0) ∂ν) =
    (∫ u, (∑ f : Fin t → Frame w L, if event u (transcript (v u) (List.ofFn f) []) then
      pathWeight π P (List.ofFn f).reverse else 0) ∂ν) := by
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun u => blind t (v u) (budget u) (event u))

private theorem sum_two_frames {X : Type} [Fintype X] (g : (Fin 2 → X) → ℝ) :
    ∑ f, g f = ∑ x, ∑ y, g ![x,y] := by
  let e : (X × X) ≃ (Fin 2 → X) :=
    { toFun := fun z => ![z.1,z.2]
      invFun := fun f => (f 0, f 1)
      left_inv := fun _ => rfl
      right_inv := by intro f; funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e g, Fintype.sum_prod_type]
  rfl

def decoded (answers : List (Site w L × Bool)) : Frame w L :=
  fun i => decide ((i,true) ∈ answers)

theorem decode_fixed (S : Finset (Site w L)) (x : Frame w L) :
    decoded ((Query.fixed S.toList).run x) = view S x := by
  funext i
  rw [Query.fixed_run]
  by_cases hi : i ∈ S <;> cases hx : x i <;> simp [decoded, view, List.mem_map, hi, hx, -Prod.exists, -Prod.forall]

def decodePair : History w L → Frame w L × Frame w L
  | [a,b] => (decoded a, decoded b)
  | _ => (fun _ => false, fun _ => false)

theorem Blind.fixedReads (blind : Blind π P k) :
    FixedReads (fun x y => π x * P x y) k := by
  intro S hS z
  let v : Viewer w L := fun _ => Query.fixed S.toList
  have budget (h : History w L) : (v h).depth ≤ k := by
    simpa [v, Query.fixed_depth] using hS
  have h := blind 2 v budget (fun h => decide (decodePair h = z))
  rw [sum_two_frames, sum_two_frames] at h
  simpa [List.ofFn_succ, v, transcript, decodePair, decode_fixed, pathWeight] using h

theorem PrivateRule.adaptive_range {r : ℕ} {S : Site w L → Type} [∀ i, Fintype (S i)]
    (a : PrivateRule S r) (hp : ∀ x, 0 ≤ π x) (ht : ∑ x, π x = 1)
    (hs : ∀ y, ∑ x, π x * a.transition x y = π y) {α : ℝ}
    (blind : Blind π a.transition ⌊α * w * L⌋₊)
    (advantage : error (a.joint π) < 1/2) : α * L < 2 * (r : ℝ) + 1 :=
  a.necessary_range π hp ht hs blind.fixedReads advantage

end ArrowTime
