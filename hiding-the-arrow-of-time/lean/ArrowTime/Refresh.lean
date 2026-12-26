module
public import ArrowTime.Pairing
@[expose] public section

/-! An update is a refresh for a small viewer if every pattern on the
watched sites of a uniform frame leaves the whole next frame uniform. -/

noncomputable section
open Finset
open scoped Classical
namespace ArrowTime
variable {w L k n : ℕ} {P : Frame w L → Frame w L → ℝ} {c : ℝ}

def evidence (c : ℝ) (S : Finset (Site w L)) (f : Frame w L) : ℝ :=
  ∑ x : Frame w L, if Agrees S f x then c else 0

def Refresh (c : ℝ) (P : Frame w L → Frame w L → ℝ) (k : ℕ) : Prop :=
  ∀ S : Finset (Site w L), S.card ≤ k → ∀ f y : Frame w L,
    (∑ x, if Agrees S f x then c * P x y else 0) = evidence c S f * c

theorem Refresh.step (h : Refresh c P k) {S : Finset (Site w L)} (hs : S.card ≤ k)
    (f : Frame w L) (l : List (Frame w L)) :
    (∑ x, if Agrees S f x then pathWeight (fun _ => c) P (x :: l) else 0) =
      evidence c S f * pathWeight (fun _ => c) P l := by
  cases l with
  | nil => simp [pathWeight, evidence]
  | cons y ys =>
    simp only [pathWeight, ← mul_assoc, ← h S hs f y, sum_mul,ite_mul,zero_mul]

theorem Refresh.product (h : Refresh c P k) (S : Fin n → Finset (Site w L))
    (hs : ∀ i, (S i).card ≤ k) (f : Fin n → Frame w L) :
    (∑ g : Fin n → Frame w L, if ∀ i, Agrees (S i) (f i) (g i) then
       pathWeight (fun _ => c) P (List.ofFn g) else 0) =
      ∏ i, evidence c (S i) (f i) := by
  induction n with
  | zero => simp [pathWeight]
  | succ n ih =>
    let E := Fin.consEquiv (fun _ : Fin (n+1) => Frame w L)
    rw [← E.sum_comp, Fintype.sum_prod_type,sum_comm,Fin.prod_univ_succ]
    rw [← ih (fun i => S i.succ) (fun i => hs i.succ) (fun i => f i.succ), mul_sum]
    refine sum_congr rfl fun g _ => ?_
    simp only [E,Fin.consEquiv_apply, Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,
      List.ofFn_succ]
    by_cases he : ∀ i : Fin n, Agrees (S i.succ) (f i.succ) (g i)
    · simp only [he,implies_true,and_true,↓reduceIte]
      exact h.step (hs 0) _ _
    · simp [he]

private theorem reversed {X : Type} (g : Fin n → X) :
    (List.ofFn g).reverse = List.ofFn (fun i => g i.rev) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_reverse,Fin.rev,Nat.sub_sub,Nat.add_comm 1]

theorem Refresh.schedule (h : Refresh c P k) :
    ScheduleBlind (fun _ => c) P k := by
  intro t S hs f
  rw [h.product S hs f]
  let E := (Fin.revPerm (n := t)).symm.arrowCongr (Equiv.refl (Frame w L))
  calc
    _ = ∏ i : Fin t, evidence c (S i.rev) (f i.rev) :=
      (Equiv.prod_comp Fin.revPerm (fun i => evidence c (S i) (f i))).symm
    _ = _ := by
      rw [← h.product (fun i : Fin t => S i.rev) (fun i => hs i.rev) (fun i => f i.rev)]
      symm
      refine Fintype.sum_equiv E _ _ fun g => ?_
      have eq : E g = fun i => g i.rev := rfl
      rw [eq,reversed]
      have rev : (∀ i : Fin t, Agrees (S i.rev) (f i.rev) (g i.rev)) ↔ ∀ i : Fin t, Agrees (S i) (f i) (g i) :=
        ⟨fun a i => by simpa using a i.rev, fun a i => a i.rev⟩
      exact if_congr rev.symm rfl rfl

theorem Refresh.adaptive (h : Refresh c P k) : Blind (fun _ => c) P k :=
  h.schedule.adaptive

end ArrowTime
