module

public import LightLabel.LastTwo

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

theorem pattern_interval {f : Poly} {s : Finset ℤ} {w a b : ℤ}
    (h : ∀ u ∈ s, a ≤ f.coeff (w-u) ∧ f.coeff (w-u) ≤ b) :
    s.card*a ≤ (pattern s*f).coeff w ∧ (pattern s*f).coeff w ≤ s.card*b := by
  rw [pattern_mul]
  constructor
  · simpa using sum_le_sum (s:=s) (f:=fun _ => a) (g:=fun u => f.coeff (w-u))
      (fun u hu => (h u hu).1)
  · simpa using sum_le_sum (s:=s) (g:=fun _ => b) (f:=fun u => f.coeff (w-u))
      (fun u hu => (h u hu).2)

theorem pattern_range {f : Poly} {b : ℤ} (h : ∀ i, 0 ≤ f.coeff i ∧ f.coeff i ≤ b)
    (s : Finset ℤ) (n : ℕ) (w : ℤ) :
    0 ≤ (pattern s^n*f).coeff w ∧ (pattern s^n*f).coeff w ≤ (s.card:ℤ)^n*b := by
  induction n generalizing w with
  | zero => simpa using h w
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    simpa only [mul_zero] using pattern_interval (s:=s) (w:=w) (fun u _ => ih (w-u))

theorem Binary.limits {P : Poly} (h : Binary P) (i : ℤ) :
    0 ≤ P.coeff i ∧ P.coeff i ≤ 1 := by have := h i;omega

namespace Table
variable (D : Table)

def TailOK (P W : Poly) : Prop :=
  ∀ i, i < 2*D.t → 0 ≤ (D.Y*W).coeff i ∧ (D.Y*W).coeff i ≤ P.coeff i

theorem tail_c : D.TailOK D.cx D.sg := by
  intro i hi
  rw [D.yb_left hi.le,D.c_at]
  exact ⟨(D.yb_le hi.le).1,(D.yb_le hi.le).2.1⟩

theorem tail_j (ht : D.t < D.s) : D.TailOK D.J (D.V D.s) := by
  intro i hi
  rw [D.yb_right ht hi.le]
  exact D.yb_le_j ht hi

theorem third_range {P W : Poly} (hb : Binary P) (hy : D.TailOK P W)
    {w : ℤ} (hw : w ≤ 3*D.t) :
    -2*(D.back.card:ℤ) ≤ (D.column P W 3).coeff w ∧
    (D.column P W 3).coeff w ≤ D.U.card := by
  have hl : 0 ≤ (D.X*P).coeff w ∧ (D.X*P).coeff w ≤ D.front.card := by
    simpa [X] using pattern_range hb.limits D.front 1 w
  let A := -(P+P)+3*(D.Y*W)
  have hh : ∀ u ∈ D.back, -2 ≤ A.coeff (w-u) ∧ A.coeff (w-u) ≤ 1 := by
    intro u hu
    have h := (mem_filter.mp hu).2
    have := hy (w-u) (by omega)
    have := hb.limits (w-u)
    unfold A
    rw [show 3*(D.Y*W)=D.Y*W+D.Y*W+D.Y*W by ring]
    simp only [add_coeff,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply]
    omega
  have he := pattern_interval hh
  have h : D.Y = pattern D.back := rfl
  rw [← h] at he
  rw [column,add_coeff]
  unfold A at he
  have := D.card_split
  omega

end Table
end LightLabel
