module

public import LightLabel.Interior

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

def s := D.m-D.t
def delta := D.s-D.t

theorem tpos : 0 < D.t := D.light.1
theorem spos : 0 < D.s := sub_pos.mpr D.light.2.1
theorem split : D.t+D.s = D.m := by unfold s; omega

theorem pos_set : (D.U.erase 0).Nonempty := by
  have := D.light
  exact ⟨D.m,mem_erase.mpr ⟨by omega,D.last⟩⟩

def r := (D.U.erase 0).min' D.pos_set

theorem r_mem : D.r ∈ D.U := (mem_erase.mp (min'_mem _ D.pos_set)).2

theorem r_pos : 0 < D.r :=
  lt_of_le_of_ne (D.first _ D.r_mem) (mem_erase.mp (min'_mem _ D.pos_set)).1.symm

theorem r_le {u : ℤ} (hu : u ∈ D.U) (he : u ≠ 0) : D.r ≤ u :=
  min'_le _ _ (mem_erase.mpr ⟨he,hu⟩)

theorem r_lt_s (ht : D.t < D.s) : D.r < D.s := by
  obtain ⟨u,hu,ho,hm⟩ := D.interior ht
  have := D.r_le hu ho.ne'
  have := D.r_le (D.symmetry u hu) (by omega)
  have := D.split
  omega

theorem binary_rows (f : ℤ → ℤ) {i : ℤ} (hi : i < D.r)
    (hn : ∀ j < 0, f j = 0) : (∑ u ∈ D.U, f (i-u)) = f i := by
  rw [sum_eq_single_of_mem 0 D.zero,sub_zero]
  intro u hu he
  exact hn _ (by have := D.r_le hu he; omega)

theorem small (i : ℤ) (hi : i < D.r) : D.c i = D.b i + D.a*D.b (i-D.t) := by
  rw [c,total,sum_eq_single_of_mem 0 D.zero,sub_zero]
  intro u hu he
  exact D.neg _ (by have := D.r_le hu he; omega)

theorem prev_zero {i : ℤ} (hi : i < D.r) (hz : D.b i = 0) :
    D.b (i-D.t) = 0 ∧ D.c i = 0 := by
  have h := D.digits i
  rw [D.small i hi,hz,zero_add] at h
  have hh : D.a * D.b (i-D.t) < 1 := by
    exact (mul_le_of_le_one_right D.wt.1.le (D.bounds _).2).trans_lt D.wt.2
  have he := h.resolve_right hh.ne
  exact ⟨(mul_eq_zero.mp he).resolve_left D.wt.1.ne',by rw [D.small i hi,hz,zero_add,he]⟩

theorem before_r (j : ℕ) : D.b (D.r-(j:ℤ)*D.t) = 0 := by
  induction j with
  | zero => simpa using D.diff D.zero D.r_mem D.r_pos.ne
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← sub_sub]
    by_cases he : j=0
    · subst j
      simpa using D.missing D.r_mem
    · exact (D.prev_zero (sub_lt_self _ (mul_pos (by omega) D.tpos)) ih).1

theorem full {i u : ℤ} (hu : u ∈ D.U) (hi : 0 < D.b i) : D.bit (i+u) = 1 := by
  have h := D.term hu (i+u)
  rw [add_sub_cancel_right] at h
  have he : 0 < D.c (i+u) := add_pos_of_pos_of_nonneg (hi.trans_le h)
    (mul_nonneg D.wt.1.le (D.bounds _).1)
  exact (D.bit_cases _).resolve_left (fun e ↦ by
    rw [← D.bit_val,e,Int.cast_zero] at he
    exact lt_irrefl _ he)

theorem ones {j : ℕ} (hj : j < D.d) {u : ℤ} (hu : u ∈ D.U) :
    D.bit (j*D.t+u) = 1 := D.full hu (D.multiples hj)

end Table

end LightLabel
