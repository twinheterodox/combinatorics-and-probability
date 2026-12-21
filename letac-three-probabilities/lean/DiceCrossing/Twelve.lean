module

public import DiceCrossing.Resolve
public import DiceCrossing.Multiple0
public import DiceCrossing.Multiple1
public import DiceCrossing.Multiple2
public import DiceCrossing.Multiple3
public import DiceCrossing.Multiple4
public import DiceCrossing.Multiple5
public import DiceCrossing.Multiple6
public import DiceCrossing.Multiple7
public import DiceCrossing.Multiple8
public import DiceCrossing.Multiple9
public import DiceCrossing.Multiple10
public import DiceCrossing.Multiple11

@[expose] public section
noncomputable section
namespace DiceCrossing.Five
open Letac.Rolls
variable {a b u v : ℝ}

theorem branch0 (h : Row a b u v v 0 b) : False := by
  have e₂ := h.eq2
  have e₃ := h.eq3
  have hb : b = 1-a := by linarith [h.sum]
  apply resolve start0 checked0 h
  rw [hb] at e₂ e₃ ⊢
  unfold Start.realizes
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [start0,val] <;> try ring1
  · intro hz
    exact h.ha.irrational ⟨((1:ℚ)/2),by norm_num; linarith⟩
  all_goals first | linear_combination (a+0)*e₂ - e₃ | linear_combination e₃ - (1-a+0)*e₂

theorem branch1 (h : Row a b u v v 0 v) : False := by
  have e₂ := h.eq2
  have e₃ := h.eq3
  have hb : b = 1-a := by linarith [h.sum]
  apply resolve start1 checked1 h
  rw [hb] at e₂ e₃ ⊢
  unfold Start.realizes
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [start1,val] <;> try ring1
  · intro hz
    exact h.ha.irrational ⟨((0:ℚ)/2),by norm_num; linarith⟩
  all_goals first | linear_combination (a+1)*e₂ - e₃ | linear_combination e₃ - (1-a+0)*e₂ | linear_combination -((a+1)*e₂-e₃)

theorem branch2 (h : Row a b u v v a 0) : False := by
  have e₂ := h.eq2
  have e₃ := h.eq3
  have hb : b = 1-a := by linarith [h.sum]
  apply resolve start2 checked2 h
  rw [hb] at e₂ e₃ ⊢
  unfold Start.realizes
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [start2,val] <;> try ring1
  · intro hz
    exact h.ha.irrational ⟨((1:ℚ)/2),by norm_num; linarith⟩
  all_goals first | linear_combination (a+0)*e₂ - e₃ | linear_combination e₃ - (1-a+0)*e₂

theorem branch3 (h : Row a b u v v a v) : False := by
  have e₂ := h.eq2
  have e₃ := h.eq3
  have hb : b = 1-a := by linarith [h.sum]
  apply resolve start3 checked3 h
  rw [hb] at e₂ e₃ ⊢
  unfold Start.realizes
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [start3,val] <;> try ring1
  · intro hz
    exact h.ha.irrational ⟨((0:ℚ)/2),by norm_num; linarith⟩
  all_goals first | linear_combination (a+1)*e₂ - e₃ | linear_combination e₃ - (1-a+0)*e₂

theorem branch4 (h : Row a b u v v u 0) : False := by
  have e₂ := h.eq2
  have e₃ := h.eq3
  have hb : b = 1-a := by linarith [h.sum]
  apply resolve start4 checked4 h
  rw [hb] at e₂ e₃ ⊢
  unfold Start.realizes
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [start4,val] <;> try ring1
  · intro hz
    exact h.ha.irrational ⟨((2:ℚ)/2),by norm_num; linarith⟩
  all_goals first | linear_combination (a+0)*e₂ - e₃ | linear_combination e₃ - (1-a+1)*e₂

theorem branch5 (h : Row a b u v v u b) : False := by
  have e₂ := h.eq2
  have e₃ := h.eq3
  have hb : b = 1-a := by linarith [h.sum]
  apply resolve start5 checked5 h
  rw [hb] at e₂ e₃ ⊢
  unfold Start.realizes
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [start5,val] <;> try ring1
  · intro hz
    exact h.ha.irrational ⟨((2:ℚ)/2),by norm_num; linarith⟩
  all_goals first | linear_combination (a+0)*e₂ - e₃ | linear_combination e₃ - (1-a+1)*e₂

theorem branch6 (h : Row a b u v 0 0 v) : False := by
  have e₂ := h.eq2
  have e₃ := h.eq3
  have hb : b = 1-a := by linarith [h.sum]
  apply resolve start6 checked6 h
  rw [hb] at e₂ e₃ ⊢
  unfold Start.realizes
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [start6,val] <;> try ring1

  all_goals first | linear_combination -e₂ | linear_combination (1-a+0)*e₂ - e₃

theorem branch7 (h : Row a b u v 0 a v) : False := by
  have e₂ := h.eq2
  have e₃ := h.eq3
  have hb : b = 1-a := by linarith [h.sum]
  apply resolve start7 checked7 h
  rw [hb] at e₂ e₃ ⊢
  unfold Start.realizes
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [start7,val] <;> try ring1

  all_goals first | linear_combination -e₂ | linear_combination (1-a+0)*e₂ - e₃

theorem branch8 (h : Row a b u v 0 u v) : False := by
  have e₂ := h.eq2
  have e₃ := h.eq3
  have hb : b = 1-a := by linarith [h.sum]
  apply resolve start8 checked8 h
  rw [hb] at e₂ e₃ ⊢
  unfold Start.realizes
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [start8,val] <;> try ring1

  all_goals first | linear_combination -e₂ | linear_combination (1-a+1)*e₂ - e₃

theorem branch9 (h : Row a b u v b 0 v) : False := by
  have e₂ := h.eq2
  have e₃ := h.eq3
  have hb : b = 1-a := by linarith [h.sum]
  apply resolve start9 checked9 h
  rw [hb] at e₂ e₃ ⊢
  unfold Start.realizes
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [start9,val] <;> try ring1

  all_goals first | linear_combination -e₂ | linear_combination (1-a+0)*e₂ - e₃

theorem branch10 (h : Row a b u v b a v) : False := by
  have e₂ := h.eq2
  have e₃ := h.eq3
  have hb : b = 1-a := by linarith [h.sum]
  apply resolve start10 checked10 h
  rw [hb] at e₂ e₃ ⊢
  unfold Start.realizes
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [start10,val] <;> try ring1

  all_goals first | linear_combination -e₂ | linear_combination (1-a+0)*e₂ - e₃

theorem branch11 (h : Row a b u v b u v) : False := by
  have e₂ := h.eq2
  have e₃ := h.eq3
  have hb : b = 1-a := by linarith [h.sum]
  apply resolve start11 checked11 h
  rw [hb] at e₂ e₃ ⊢
  unfold Start.realizes
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [start11,val] <;> try ring1

  all_goals first | linear_combination -e₂ | linear_combination (1-a+1)*e₂ - e₃

end DiceCrossing.Five
