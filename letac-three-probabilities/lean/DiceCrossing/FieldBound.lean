module

public import DiceCrossing.DispatchFive
public import DiceCrossing.ProbabilityBasis

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Module
variable {A B : Die}

theorem Deal.bound (d : Deal A B) : finrank ℚ d.field ≤ 3 := by
  by_contra! h
  have hh := d.high_of_gt h
  obtain ⟨c⟩ := d.probe hh
  obtain ⟨a,b,u,v⟩ := d.grid c
  obtain ⟨x,y⟩ := both_down d c
  have r := d.reach c
  have rows (j : ℕ) (hj : 0 < j) (hj' : j ≤ 5) :=
    full.line (show full A B d.t.f j from fun i hi hle => r i hi (hle.trans hj'))
      d.h d.t.pos x y hj' hj
  have l (j : ℕ) (hj : 0 < j) (hj' : j ≤ 5) :=
    r.options d.h d.t d.s hj hj'
  have e₂ := rows 2 (by decide) (by decide)
  have e₃ := rows 3 (by decide) (by decide)
  have e₄ := rows 4 (by decide) (by decide)
  have e₅ := rows 5 (by decide) (by decide)
  simp only [sum_range_succ,sum_range_zero] at e₂ e₃ e₄ e₅
  norm_num [entry_base d.t,entry_base d.s,a,b,u] at e₂ e₃ e₄ e₅
  apply Five.dispatch (a:=d.t.a) (b:=d.s.a) (u:=d.t.u) (v:=d.s.u) _
    (l 2 (by decide) (by decide)).2 (l 3 (by decide) (by decide)).1
    (l 3 (by decide) (by decide)).2 v
  refine ⟨d.three_powers,hh,d.t.small,d.s.small,d.t.other,d.s.other,d.sum,
    by linarith,by linarith,entry A (4*d.t.f),entry B (4*d.t.f),
    entry A (5*d.t.f),entry B (5*d.t.f),?_⟩
  exact ⟨(l 4 (by decide) (by decide)).1,(l 4 (by decide) (by decide)).2,
         (l 5 (by decide) (by decide)).1,(l 5 (by decide) (by decide)).2,
         by linarith,by linarith⟩

theorem field_of_probabilities (h : Letac.uniform A B) (ha : three A) (hb : three B)
    (hn : ¬ A.fair ∨ ¬ B.fair) :
    ∃ K : IntermediateField ℚ ℝ, finrank ℚ K = 3 ∧ probabilityBasis K A ∧
      probabilityBasis K B ∧ ∃! _τ : K →ₐ[ℚ] ℝ, True := by
  have n : ¬ A.fair := hn.elim id (fun e => mt h.fair_iff.mp e)
  rcases fit h ha hb n with hd|hd
  · obtain ⟨d⟩ := hd
    exact ⟨_,d.bases ha hb d.bound⟩
  obtain ⟨d⟩ := hd
  obtain ⟨f,v,u,q⟩ := d.bases hb ha d.bound
  exact ⟨_,f,u,v,q⟩

end DiceCrossing
