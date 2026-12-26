module
public import ArrowTime.Charge
@[expose] public section

/-! Nearest correction using only local parity checks. A closed portion of
the residual is itself a valid correction and must be at least half wrong. -/

noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Clusters
variable {P : Type} [DecidableEq P]

def flag (T : Finset P) (i : P) : Bit := if i ∈ T then 1 else 0

def Pass (C : Set (Finset P)) (x : P → Bit) : Prop :=
  ∀ B ∈ C, ∑ i ∈ B, x i = 0

def Local (N : P → Finset P) (C : Set (Finset P)) : Prop :=
  ∀ B ∈ C, ∀ i ∈ B, ∀ j ∈ B, j ∈ N i

variable {C : Set (Finset P)} {N : P → Finset P} {x u : P → Bit}

omit [DecidableEq P] in
theorem pass_add (hx : Pass C x) (hu : Pass C u) : Pass C (x + u) := by
  intro B hb
  simp only [Pi.add_apply,sum_add_distrib,hx B hb,hu B hb,add_zero]

variable [Fintype P]

omit [DecidableEq P] in
@[simp] theorem in_errors {i : P} : i ∈ errors x u ↔ x i ≠ u i := by simp [errors]

theorem flag_errors (x u : P → Bit) : flag (errors x u) = x + u := by
  funext i
  simp only [flag,in_errors,Pi.add_apply]
  exact (show ∀ a b : Bit, (if a ≠ b then 1 else 0) = a + b by decide) _ _

theorem pass_closed (loc : Local N C) (hx : Pass C x) (hu : Pass C u)
    {T : Finset P} (sub : T ⊆ errors x u) (hc : Closed N (errors x u) T) :
    Pass C (flag T) := by
  intro B hb
  by_cases e : ∃ i ∈ B, i ∈ T
  · obtain ⟨i,hi,ht⟩ := e
    have hr : Pass C (flag (errors x u)) := flag_errors x u ▸ pass_add hx hu
    rw [← hr B hb]
    apply sum_congr rfl
    intro j hj
    have iff : j ∈ T ↔ j ∈ errors x u :=
      ⟨fun h => sub h,hc i ht j (loc B hb i hi j hj)⟩
    simp only [flag,iff]
  · exact sum_eq_zero fun i hi => ite_eq_right (fun h => e ⟨i,hi,h⟩)

theorem exists_nearest (C : Set (Finset P)) (z : P → Bit) :
    ∃ x, Pass C x ∧ ∀ y, Pass C y → (errors z x).card ≤ (errors z y).card := by
  let F := univ.filter (Pass C)
  have ne : F.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,fun B _ => by simp⟩⟩
  obtain ⟨x,hx,h⟩ := exists_min_image F (fun y => (errors z y).card) ne
  exact ⟨x,(mem_filter.mp hx).2,fun y hy => h y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩

def repair (C : Set (Finset P)) (z : P → Bit) := (exists_nearest C z).choose

theorem repair_pass (C : Set (Finset P)) (z : P → Bit) : Pass C (repair C z) :=
  (exists_nearest C z).choose_spec.1

theorem flip_cost (z x u : P → Bit) (T : Finset P) (sub : T ⊆ errors x u) :
    T.card + (errors z (x + flag T)).card ≤
      (errors z x).card + 2 * (T ∩ errors z u).card := by
  have eq (S : Finset P) : S.card = ∑ i : P, if i ∈ S then 1 else 0 := by
    rw [← card_filter]
    simp
  simp only [eq,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases ht : i ∈ T
  · have hn := in_errors.mp (sub ht)
    simp only [in_errors,Pi.add_apply,flag,ht,ite_true,mem_inter,true_and]
    exact (show ∀ a b c : Bit, b ≠ c →
      1 + (if a ≠ b+1 then 1 else 0) ≤ (if a ≠ b then 1 else 0) +
        2 * (if a ≠ c then 1 else 0) by decide) _ _ _ hn
  · simp [ht,flag]

theorem half_errors (loc : Local N C) (hu : Pass C u) (z : P → Bit)
    (T : Finset P) (sub : T ⊆ errors (repair C z) u)
    (hc : Closed N (errors (repair C z) u) T) :
    T.card ≤ 2 * (T ∩ errors z u).card := by
  have hx := repair_pass C z
  have good := pass_add hx (pass_closed loc hx hu sub hc)
  have le : (errors z (repair C z)).card ≤ (errors z (repair C z + flag T)).card :=
    (exists_nearest C z).choose_spec.2 _ good
  have := flip_cost z (repair C z) u T sub
  omega

end ArrowTime.Clusters
