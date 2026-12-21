module

public import LightLabel.Read

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

def bit (i : ℤ) : ℤ := if D.c i = 1 then 1 else 0

theorem bit_val (i : ℤ) : (D.bit i:ℝ) = D.c i := by
  rcases D.digits i with h|h <;> simp [bit,h]

theorem bit_cases (i : ℤ) : D.bit i = 0 ∨ D.bit i = 1 := by
  unfold bit
  split <;> simp

theorem hasRep (i : ℤ) : ∃ p, D.read p = D.b i := by
  induction i using (measure Int.toNat).wf.induction with
  | h i ih =>
    by_cases hi : i < 0
    · exact ⟨scalar 0,by rw [D.read_scalar,D.neg _ hi,Int.cast_zero]⟩
    have hr (u : ℤ) (hu : u ∈ D.U.erase 0) : ∃ p, D.read p = D.b (i-u) := by
      have hn := (mem_erase.mp hu).1
      have hp := D.first _ (mem_erase.mp hu).2
      by_cases he : i-u < 0
      · exact ⟨scalar 0,by rw [D.read_scalar,D.neg _ he,Int.cast_zero]⟩
      exact ih _ (show (i-u).toNat < i.toNat by omega)
    choose! p hp using hr
    obtain ⟨v,hv⟩ : ∃ v, D.read v = D.b (i-D.t) := by
      by_cases he : i-D.t < 0
      · exact ⟨scalar 0,by rw [D.read_scalar,D.neg _ he,Int.cast_zero]⟩
      have := D.light.1
      exact ih _ (show (i-D.t).toNat < i.toNat by omega)
    refine ⟨scalar (D.bit i) - D.act v - ∑ u ∈ D.U.erase 0, p u,?_⟩
    rw [read_sub,read_sub,read_scalar,bit_val,read_act,hv,read_sum,
      sum_congr rfl hp,c,total,← add_sum_erase _ _ D.zero,sub_zero]
    ring

def coords (i : ℤ) := (D.hasRep i).choose

theorem eval_coords (i : ℤ) : D.read (D.coords i) = D.b i := (D.hasRep i).choose_spec

def P (j : ℕ) (i : ℤ) := D.coords i j
def Sg (i : ℤ) := D.sigma (D.coords i)

theorem coord_digit {i : ℤ} {z : ℤ} (h : D.b i = (z:ℝ)) (j : ℕ) (hj : j < D.d) :
    D.P j i = if j=0 then z else 0 := by
  exact D.unique (p:=D.coords i) (v:=scalar z)
    (by rw [eval_coords,h,read_scalar]) j hj

theorem P_zero {i : ℤ} (h : D.b i = 0) {j : ℕ} (hj : j < D.d) : D.P j i = 0 := by
  simpa using D.coord_digit (z:=0) (by simpa using h) j hj

theorem P_one {i : ℤ} (h : D.b i = 1) : D.P 0 i = 1 := by
  have := D.two_le
  simpa using D.coord_digit (z:=1) (by simpa using h) 0 (by omega)

theorem equation (i : ℤ) (j : ℕ) (hj : j < D.d) :
    (∑ u ∈ D.U, D.P j (i-u)) = scalar (D.bit i) j - D.act (D.coords (i-D.t)) j := by
  have h : D.read (∑ u ∈ D.U, D.coords (i-u)) =
      D.read (scalar (D.bit i)-D.act (D.coords (i-D.t))) := by
    rw [read_sum,read_sub,read_scalar,bit_val,read_act,eval_coords,c,total]
    simp_rw [eval_coords]
    ring
  have he := D.unique h j hj
  rw [Finset.sum_apply] at he
  exact he

theorem first_eq (i : ℤ) :
    (∑ u ∈ D.U, D.P 0 (i-u)) = D.bit i-D.Sg (i-D.t) := by
  have := D.two_le
  simpa [act,scalar,Sg] using D.equation i 0 (by omega)

theorem step (i : ℤ) (j : ℕ) (hj : j+1 < D.d) :
    (∑ u ∈ D.U, D.P (j+1) (i-u)) = D.P j (i-D.t) := by
  simpa [act,scalar,P] using D.equation i (j+1) hj

end Table

end LightLabel
