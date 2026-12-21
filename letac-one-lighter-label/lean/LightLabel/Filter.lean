module

public import LightLabel.Prefix

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

def front := D.U.filter (· < D.t)
def back := D.U.filter (D.t < ·)
def X := pattern D.front
def Y := pattern D.back

theorem partition : D.Ux = D.X+D.Y := by
  have he : D.back = D.U.filter (fun u => ¬ u < D.t) := by
    ext u
    simp only [back,mem_filter]
    have h : u ∈ D.U → u ≠ D.t := fun hu hh => D.light.2.2 (hh ▸ hu)
    exact ⟨fun ⟨hu,ht⟩ => ⟨hu,by omega⟩,fun ⟨hu,ht⟩ => ⟨hu,by have := h hu;omega⟩⟩
  rw [X,Y,he,Ux,front,pattern,pattern,pattern,sum_filter_add_sum_filter_not]

theorem Y_late : Starts D.Y (D.t+1) := by
  intro i hi
  rw [Y,pattern_coeff,ite_eq_right (fun h => by have := (mem_filter.mp h).2;omega)]

structure Slice (P W : Poly) : Prop where
  bits : Binary P
  low : Low W
  one : W.coeff 0 = 1
  agree : Starts (D.Ux*W-P) (3*D.t)

def column (P W : Poly) : ℕ → Poly
  | 0 => 1
  | 1 => W
  | 2 => P-3*(D.Y*W)
  | 3 => D.X*P + D.Y*(-(P+P)+3*(D.Y*W))
  | 4 => D.X^2*P-D.X*(D.Y*P)+D.Y^2*(P-D.Y*W)
  | n+5 => D.Ux^n * (D.X^3*P)

theorem advance {P W : Poly} (h : D.Slice P W) (l : ℕ) (hl : l < 5) :
    Starts (D.Ux*D.column P W l-D.column P W (l+1)) (l*D.t+1) := by
  have hy := D.Y_late
  have ht := D.tpos
  have ha := h.agree
  interval_cases l
  · intro i hi
    norm_num [column] at hi ⊢
    by_cases hz : i=0
    · rw [hz,D.U_zero,h.one,sub_self]
    · rw [D.U_low _ (by omega),h.low _ (by omega),sub_self]
  · rw [column,column,sub_sub_eq_add_sub,add_sub_right_comm]
    exact (ha.down (by simp;omega)).add ((hy.mul h.low).triple.down (by simp))
  · rw [column,column,show D.Ux*(P-3*(D.Y*W)) -
        (D.X*P + D.Y*(-(P+P)+3*(D.Y*W))) =
        -(3*(D.Y*(D.Ux*W-P))) + -(3*(D.Y^2*W)) by rw [D.partition];ring]
    exact (((hy.prod ha).triple.neg).down (by norm_num;omega)).add
      (((hy.power 2).mul h.low).triple.neg.down (by norm_num;omega))
  · rw [column,column,show D.Ux*(D.X*P + D.Y*(-(P+P)+3*(D.Y*W))) -
        (D.X^2*P-D.X*(D.Y*P)+D.Y^2*(P-D.Y*W)) =
        3*(D.Y^2*(D.Ux*W-P))+D.Y^3*W by rw [D.partition];ring]
    exact (((hy.power 2).prod ha).triple.down (by norm_num;omega)).add
      (((hy.power 3).mul h.low).down (by norm_num;omega))
  · rw [column,column,pow_zero,one_mul,show D.Ux*
        (D.X^2*P-D.X*(D.Y*P)+D.Y^2*(P-D.Y*W)) - D.X^3*P =
        -(D.Y^3*(D.Ux*W-P)) by rw [D.partition];ring]
    exact ((hy.power 3).prod ha).neg.down (by norm_num;omega)
end Table
end LightLabel
