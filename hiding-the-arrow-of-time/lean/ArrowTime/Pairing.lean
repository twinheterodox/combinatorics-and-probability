module
public import ArrowTime.Schedule
@[expose] public section

/-! Alternating frame permutations for uniform stationary movies. The
permutation may depend on the observed set. It must preserve the read bits
and undo transition reversal when applied at either endpoint. -/

noncomputable section
open Finset
open scoped Classical
namespace ArrowTime
variable {w L k n : ℕ}
variable {π ρ : (Frame w L) → ℝ} {P Q : (Frame w L) → (Frame w L) → ℝ}

private theorem path_append_two (π : (Frame w L) → ℝ) (P : (Frame w L) → (Frame w L) → ℝ) (xs : List (Frame w L)) (y x : (Frame w L)) :
    pathWeight π P (xs ++ [y,x]) = pathWeight π P (xs ++ [y]) * P y x := by
  induction xs generalizing π with
  | nil => simp [pathWeight]
  | cons z zs ih =>
    simp only [List.cons_append, pathWeight]
    rw [ih, mul_assoc]

theorem path_reverse_uniform (c : ℝ) (P : (Frame w L) → (Frame w L) → ℝ) (xs : List (Frame w L)) :
    pathWeight (fun _ => c) P xs.reverse =
      pathWeight (fun _ => c) (fun x y => P y x) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [pathWeight]
    | cons y ys =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        path_append_two, ← List.reverse_cons, ih]
      simp only [pathWeight]
      ring

theorem path_transport (E : Fin n → Equiv.Perm (Frame w L))
    (start : ∀ i : Fin n, i.val = 0 → ∀ x, π x = ρ (E i x))
    (step : ∀ i j : Fin n, j.val = i.val + 1 → ∀ x y, P x y = Q (E i x) (E j y))
    (f : Fin n → (Frame w L)) :
    pathWeight π P (List.ofFn f) =
      pathWeight ρ Q (List.ofFn fun i => E i (f i)) := by
  revert start step
  induction n generalizing π ρ with
  | zero => simp [pathWeight]
  | succ n ih =>
    intro start step
    rw [List.ofFn_succ, List.ofFn_succ, pathWeight, pathWeight, start 0 rfl]
    congr 1
    apply ih (fun i => E i.succ)
    · intro i hi x
      exact step 0 i.succ (by simp [hi]) (f 0) x
    · intro i j hij
      exact step i.succ j.succ (by simp [hij])

def EndpointPairing (P : (Frame w L) → (Frame w L) → ℝ) (k : ℕ) : Prop :=
  ∀ S : Finset (Site w L), S.card ≤ k → ∃ e : Equiv.Perm (Frame w L),
    (∀ x, Agrees S x (e x)) ∧
    (∀ x y, P x y = P (e y) x) ∧ (∀ x y, P x y = P y (e x))

theorem EndpointPairing.schedule (exchange : EndpointPairing P k) (c : ℝ) :
    ScheduleBlind (fun _ => c) P k := by
  intro t S budget f
  choose e same left right using fun i => exchange (S i) (budget i)
  let E (i : Fin t) : Equiv.Perm (Frame w L) :=
    if i.val % 2 = 0 then Equiv.refl _ else e i
  have unchanged (i : Fin t) (x : (Frame w L)) : Agrees (S i) x (E i x) := by
    dsimp [E]
    split
    · exact fun _ _ => rfl
    · exact same i x
  have edge (i j : Fin t) (next : j.val = i.val + 1) (x y : (Frame w L)) :
      P x y = P (E j y) (E i x) := by
    by_cases he : i.val % 2 = 0
    · have ho : j.val % 2 ≠ 0 := by omega
      simpa [E, he, ho] using left j x y
    · have ho : j.val % 2 = 0 := by omega
      simpa [E, he, ho] using right i x y
  let A : Equiv.Perm (Fin t → (Frame w L)) := Equiv.piCongrRight E
  refine Fintype.sum_equiv A _ _ fun g => ?_
  have match_iff : (∀ i, Agrees (S i) (f i) (g i)) ↔ ∀ i, Agrees (S i) (f i) (A g i) := by
    constructor
    · intro h i x hx
      exact (h i x hx).trans (unchanged i (g i) x hx)
    · intro h i x hx
      exact (h i x hx).trans (unchanged i (g i) x hx).symm
  have transport := path_transport (π := fun _ => c) (ρ := fun _ => c)
    (P := P) (Q := fun x y => P y x) E (fun _ _ _ => rfl) edge g
  rw [path_reverse_uniform]
  simp only [← match_iff]
  exact if_congr Iff.rfl transport rfl

theorem EndpointPairing.adaptive (exchange : EndpointPairing P k) (c : ℝ) :
    Blind (fun _ => c) P k :=
  (exchange.schedule c).adaptive

end ArrowTime
