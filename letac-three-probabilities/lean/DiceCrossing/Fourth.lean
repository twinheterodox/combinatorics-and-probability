module

public import DiceCrossing.NotReal

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Module
variable {A B : Die}

def high (a : ℝ) : Prop := ∀ r s t u : ℚ, (r:ℝ)+s*a+t*a^2+u*a^3=0 → u = 0

theorem Deal.high_of_gt (d : Deal A B) (h : 3 < finrank ℚ d.field) : high d.t.a := by
  have hi : IsIntegral ℚ d.t.a := (d.t.integ d.h).tower_top
  rw [field,IntermediateField.adjoin.finrank hi] at h
  let f : Fin 4 → Fin (minpoly ℚ d.t.a).natDegree := Fin.castLE h
  have hf : Function.Injective f := Fin.castLE_injective h
  have li : LinearIndependent ℚ (fun i : Fin 4 => d.t.a ^ (i:ℕ)) :=
    (linearIndependent_pow (K:=ℚ) d.t.a).comp f hf
  intro r s t u e
  have l := Fintype.linearIndependent_iff.mp li ![r,s,t,u]
  have eq : ∑ i : Fin 4, ![r,s,t,u] i • d.t.a^(i:ℕ) = 0 := by
    simp [Fin.sum_univ_succ,Rat.smul_def]
    linarith
  exact l eq 3

end DiceCrossing
