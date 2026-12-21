module

public import LightLabel.Totals

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem empty_gap (hs : D.t < D.r) : D.t < D.s ∧ 2*D.r < D.s ∧ D.r < D.delta := by
  have := D.three_r
  have := D.split
  have := D.r_pos
  unfold delta
  omega

theorem small_total (hs : D.t < D.r) {h : ℕ} (hb : D.Break h) (i : ℤ)
    (hi : i < h*D.t) (hr : i < D.t+D.r) :
    (D.Sg i:ℝ) = D.b i + D.a*D.b (i-D.t) := by
  have he := D.sum_Sg (D.empty_gap hs).1 hb i hi
  have h := D.bit_val i
  rw [← he,c,total,← add_sum_erase D.U _ D.zero,← add_sum_erase D.U (fun u ↦ D.b (i-u))
    D.zero,sub_zero,Int.cast_add,Int.cast_sum] at h
  have he' : (∑ u ∈ D.U.erase 0, (D.Sg (i-u):ℝ)) =
      ∑ u ∈ D.U.erase 0, D.b (i-u) := by
    refine sum_congr rfl fun u hu ↦ ?_
    obtain ⟨hn,hm⟩ := mem_erase.mp hu
    have := D.r_le hm hn
    have := D.two_le
    rw [D.sg_short _ 1 (by omega) (by norm_cast;omega),sum_range_one,
      Nat.zero_add,D.trace (D.empty_gap hs).1,one_mul]
    exact D.early (by omega)
  rw [he'] at h
  linarith

theorem heavy_small (hs : D.t < D.r) {h : ℕ} (hb : D.Break h) (i : ℤ)
    (hi : i < h*D.t) (hr : i < D.t+D.r) :
    (D.Sg i = 0 ∧ D.b i = 0) ∨ (D.Sg i = 1 ∧ 1/2 < D.b i) := by
  have he := D.small_total hs hb i hi hr
  have hc := D.cap i
  have ht := D.term D.zero i
  rw [sub_zero] at ht
  have hp : (0:ℝ) ≤ D.Sg i := he.symm ▸ add_nonneg (D.bounds _).1
    (mul_nonneg D.wt.1.le (D.bounds _).1)
  have hl : (D.Sg i:ℝ) ≤ 1 := by linarith
  norm_cast at hp hl
  rcases (show D.Sg i = 0 ∨ D.Sg i = 1 by omega) with hz|hz
  · rw [hz,Int.cast_zero] at he
    exact Or.inl ⟨hz,by linarith [(D.bounds i).1,mul_nonneg D.wt.1.le (D.bounds (i-D.t)).1]⟩
  · rw [hz,Int.cast_one] at he
    have := D.r_pos
    exact Or.inr ⟨hz,by linarith [D.half (by omega),mul_le_of_le_one_right D.wt.1.le (D.bounds (i-D.t)).2]⟩

theorem lone_heavy {i u v : ℤ} (hu : u ∈ D.U) (hv : v ∈ D.U)
    (h : 1/2 < D.b (i-u)) (h' : 1/2 < D.b (i-v)) : u = v := by
  by_contra hn
  linarith [D.two hu hv hn i,D.capRow i]

theorem filled (hs : D.t < D.r) {h : ℕ} (hb : D.Break h) {i : ℤ}
    (hi : i ≤ h*D.t) (hr : i < D.t+2*D.r) (hp : 0 < D.residual i) :
    D.b i+D.a*D.b (i-D.t)=1 ∧ 1/2 < D.b i := by
  have aux (u : ℤ) (hu : u ∈ D.U) (hn : u ≠ 0) :=
    D.heavy_small hs hb (i-u) (by have := D.r_le hu hn;have := D.r_pos;omega)
      (by have := D.r_le hu hn;omega)
  have he := D.clear_row (i:=i) (by
    intro u hu hn
    rcases aux _ hu hn with h₁|h₁
    · exact h₁.2
    have h' := single_le_sum (s:=D.U.erase 0) (f:=fun v ↦ D.Sg (i-v))
      (fun v hv ↦ by
        obtain ⟨hn',hv'⟩ := mem_erase.mp hv
        rcases aux v hv' hn' with ha|ha <;> omega) (mem_erase.mpr ⟨hn,hu⟩)
    have := D.bit_cases i
    unfold residual at hp
    omega)
  have hc : D.bit i = 1 := by
    have h' := sum_nonneg (s:=D.U.erase 0) (f:=fun v ↦ D.Sg (i-v)) (fun v hv ↦ by
      obtain ⟨hn',hv'⟩ := mem_erase.mp hv
      rcases aux v hv' hn' with ha|ha <;> omega)
    have := D.bit_cases i
    unfold residual at hp
    omega
  rw [← D.bit_val,hc,Int.cast_one] at he
  refine ⟨he.symm,?_⟩
  have := D.r_pos
  linarith [D.half (by omega),mul_le_of_le_one_right D.wt.1.le (D.bounds (i-D.t)).2]

end Table
end LightLabel
