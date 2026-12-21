module

public import DiceCrossing.LetacValues.Integral

@[expose] public section
noncomputable section
namespace Letac.Columns
open Polynomial Finset
variable {a u v : ℝ} {i j : ℕ} {c d : ℤ}

/-- A representative of degree strictly below the cutoff, including zero. -/
def Below (a : ℝ) (j : ℕ) (v : ℝ) : Prop :=
  ∃ p : ℤ[X], aeval a p = v ∧ ∀ k, j ≤ k → p.coeff k = 0

def Column (a : ℝ) (j : ℕ) (c : ℤ) (v : ℝ) : Prop :=
  ∃ p : ℤ[X], aeval a p = v ∧ (∀ k, j < k → p.coeff k = 0) ∧ p.coeff j = c

theorem Below.zero : Below a j 0 := ⟨0,by simp,by simp⟩

theorem Below.int (c : ℤ) : Below a (j+1) c := by
  refine ⟨C c,by simp,fun k hk ↦ ?_⟩
  rw [coeff_C];split <;> omega

theorem Below.sub (hu : Below a j u) (hv : Below a j v) : Below a j (u-v) := by
  obtain ⟨p,rfl,hp⟩ := hu
  obtain ⟨q,rfl,hq⟩ := hv
  exact ⟨p-q,by simp,fun k hk ↦ by simp [hp k hk,hq k hk]⟩

theorem Below.add (hu : Below a j u) (hv : Below a j v) : Below a j (u+v) := by
  obtain ⟨p,rfl,hp⟩ := hu
  obtain ⟨q,rfl,hq⟩ := hv
  exact ⟨p+q,by simp,fun k hk ↦ by simp [hp k hk,hq k hk]⟩

theorem Below.sum {S : Finset ℤ} {g : ℤ → ℝ} (h : ∀ x ∈ S, Below a j (g x)) :
    Below a j (∑ x ∈ S, g x) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Below.zero (a:=a) (j:=j))
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun _ hj ↦ h _ (mem_insert_of_mem hj)))

theorem Below.shift (hu : Below a j u) : Below a (j+1) (a*u) := by
  obtain ⟨p,rfl,hp⟩ := hu
  refine ⟨X*p,by simp,fun k hk ↦ ?_⟩
  cases k with
  | zero => omega
  | succ n => rw [coeff_X_mul,hp n (by omega)]

theorem Below.column (hu : Below a j u) : Column a j 0 u := by
  obtain ⟨p,rfl,hp⟩ := hu
  exact ⟨p,rfl,fun k hk ↦ hp k hk.le,hp j le_rfl⟩

theorem Column.int (c : ℤ) : Column a 0 c c := by
  refine ⟨C c,by simp,fun k hk ↦ ?_,by simp⟩
  rw [coeff_C];split <;> omega

theorem Column.sub (hu : Column a j c u) (hv : Column a j d v) :
    Column a j (c-d) (u-v) := by
  obtain ⟨p,rfl,hp,rfl⟩ := hu
  obtain ⟨q,rfl,hq,rfl⟩ := hv
  exact ⟨p-q,by simp,fun k hk ↦ by simp [hp k hk,hq k hk],by simp⟩

theorem Column.shift (hu : Column a j c u) : Column a (j+1) c (a*u) := by
  obtain ⟨p,rfl,hp,rfl⟩ := hu
  refine ⟨X*p,by simp,fun k hk ↦ ?_,by rw [coeff_X_mul]⟩
  cases k with
  | zero => omega
  | succ n => rw [coeff_X_mul,hp n (by omega)]

end Letac.Columns
