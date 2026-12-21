module

public import LightLabel.Columns

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

open LaurentPolynomial

def Z (i : ℤ) := D.J.coeff i-D.bit i
def E (i : ℤ) := (∑ u ∈ D.U, D.Z (i-u))-D.J.coeff (i-D.s)+D.bit (i-D.t)

theorem jump_eq (ht : D.t < D.s) :
    D.Ux*(D.J-D.cx)-T D.s*D.J+T D.t*D.cx = D.changeAt 2 D.jump := by
  have ha : D.J-D.cx = T D.s * D.V D.s - T D.t * D.V D.t := by
    rw [← D.Q_s,← D.Q_t,Q,Q,add_sub_add_left_eq_sub]
  rw [ha,← D.Q_s,← D.Q_t,show D.Ux*(T D.s*D.V D.s-T D.t*D.V D.t)-
    T D.s*D.Q D.s+T D.t*D.Q D.t =
    T D.s*(D.Ux*D.V D.s-D.Q D.s)-T D.t*(D.Ux*D.V D.t-D.Q D.t) by ring,
    D.V_diff (D.trace ht),D.V_diff (D.trace ht),mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [pow_succ _ (j+1),pow_succ _ (j+1)]
  ring

theorem E_coeff (ht : D.t < D.s) (i : ℤ) :
    (D.changeAt 2 D.jump).coeff i = D.E i := by
  rw [← D.jump_eq ht,add_coeff,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    Ux,pattern_mul,shift_coeff,shift_coeff,D.c_at]
  simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,D.c_at,E,Z]

structure Break (h : ℕ) : Prop where
  big : 3 ≤ h
  bound : h+1 < D.d
  ne : D.jump (h-1) ≠ 0
  earlier : ∀ i < h-1, D.jump i = 0

theorem departure (ht : D.t < D.s) : ∃ h, D.Break h := by
  obtain ⟨h,hk,hn,ha⟩ := D.differs 1 (.inr rfl)
  have he := D.trace ht
  have he' := (D.second ht).1
  have he'' := D.third ht
  have hb : 3 ≤ h := by rcases h with _|(_|(_|h)) <;> first | contradiction | omega
  refine ⟨h,hb,hk,?_,?_⟩
  · rw [jump,show h-1+1=h by omega,show h-1+2=h+1 by omega,
      ite_eq_left (by omega)]
    have hh := ha (h-1) (by omega)
    rw [show h-1+1=h by omega] at hh
    omega
  · intro i hi
    rw [jump,ite_eq_left (by omega),ha (i+1) (by omega),ha i (by omega),sub_self]

theorem readings (ht : D.t < D.s) {h : ℕ} (hb : D.Break h) :
    D.E (↑(h+1)*D.t) = -D.jump (h-1) ∧
    D.E (↑(h+1)*D.t+D.r) = D.jump (h-1)*(D.J.coeff (D.r-↑(h+1)*D.delta)+↑h-1) := by
  have := hb.bound
  have := hb.big
  have hx := D.comparison (l:=2) (by omega) ht hb.earlier (by omega)
  rw [show h-1+2=h+1 by omega,D.E_coeff ht,D.E_coeff ht,Nat.cast_sub (by omega),
    Nat.cast_one,← add_sub_assoc] at hx
  exact hx

theorem totals {h : ℕ} (hb : D.Break h) {u : ℤ} (hu : u ∈ D.U) :
    D.bit (↑(h+1)*D.t+u-D.t) = 1 := by
  have := hb.bound
  rw [show ↑(h+1)*D.t+u-D.t=↑h*D.t+u by push_cast;ring]
  exact D.ones (by omega) hu

end Table
end LightLabel
