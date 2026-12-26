module
public import ArrowTime.Shift
@[expose] public section

/-! A single comparison assignment across the entire system, including
any shared interface variables. Its existence is deterministic. -/
noncomputable section
open Finset
namespace ArrowTime
open Clusters
variable {P : Type} [DecidableEq P] [Fintype P] {N : P → Finset P}

theorem Clusters.parts_sum (sym : Sym N) (R : Finset P) (p : P) :
    ∑ C ∈ parts N R, flag C p = flag R p := by
  by_cases e : p ∈ R
  · obtain ⟨C,⟨hc,hp⟩,uniq⟩ := part_unique N R sym e
    rw [sum_eq_single_of_mem C hc]
    · simp [flag,e,hp]
    · exact fun D hd ne => ite_eq_right (fun h => ne (uniq D ⟨hd,h⟩))
  · rw [flag,ite_eq_right e]
    exact sum_eq_zero fun _ hc => ite_eq_right fun h => e (part_sub N R hc h)

namespace Parallel
variable {E V : Type} (a : Parallel E V P)

def assignment (x : V → ℕ → Bit) (N : P → Finset P) (R : Finset P) (v : V) : Bit :=
  x v 0 + ∑ C ∈ parts N R, a.shift C v

def Broken (N : P → Finset P) (R : Finset P) (e : E) : Prop :=
  ∃ p ∈ R, a.Touch e p ∧ a.width e ≤ (reach N R {p}).card

theorem common (sym : Sym N) (loc : Local N a.checks) (b : E → Bit)
    (x : V → ℕ → Bit) (y : P → Bit) (pass : Pass a.checks y) (e : E) :
    let R := errors y (a.clean b x)
    a.first y e ≠ a.row b (a.assignment x N R) e → a.Broken N R e := by
  intro R bad
  by_contra hn
  have correct (C : Finset P) (hc : C ∈ parts N R) :
      a.first (flag C) e = ∑ v ∈ a.vars e, a.shift C v := by
    have ok := pass_closed loc pass (a.clean_pass b x) (part_sub N R hc)
      (part_closed N R hc)
    exact by_contra (fun h => hn (a.single_part sym hc ok e h))
  have eq : a.first y e + a.row b (fun v => x v 0) e =
      ∑ v ∈ a.vars e, ∑ C ∈ parts N R, a.shift C v := by
    rw [sum_comm,← sum_congr rfl correct,← a.clean_first b x e]
    simp only [first,parts_sum sym]
    rw [show flag R = y + a.clean b x from flag_errors _ _,Pi.add_apply]
  apply bad
  have roweq : a.row b (a.assignment x N R) e =
      a.row b (fun v => x v 0) e + ∑ v ∈ a.vars e, ∑ C ∈ parts N R, a.shift C v := by
    simp only [row,assignment,sum_add_distrib,add_assoc]
  rw [roweq,← eq]
  exact (show ∀ u v : Bit, u = v + (u + v) by decide) _ _

def estimate (z : P → Bit) : E → Bit := a.first (repair a.checks z)

theorem after_repair (sym : Sym N) (loc : Local N a.checks) (b : E → Bit)
    (x : V → ℕ → Bit) (z : P → Bit) :
    let R := errors (repair a.checks z) (a.clean b x)
    ∃ u : V → Bit, ∀ e, a.estimate z e ≠ a.row b u e → a.Broken N R e :=
  ⟨_,a.common sym loc b x _ (repair_pass _ _)⟩

end Parallel
end ArrowTime
