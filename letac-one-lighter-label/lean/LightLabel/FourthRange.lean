module

public import LightLabel.Ranges

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem fourth_range {P W : Poly} (hb : Binary P) (hy : D.TailOK P W)
    {w : ℤ} (hw : w ≤ 4*D.t) :
    -((D.front.card:ℤ)*D.back.card) ≤ (D.column P W 4).coeff w ∧
    (D.column P W 4).coeff w ≤ (D.front.card:ℤ)^2+(D.back.card:ℤ)^2 := by
  have hl : 0 ≤ (D.X^2*P).coeff w ∧ (D.X^2*P).coeff w ≤ (D.front.card:ℤ)^2 := by
    simpa [X] using pattern_range hb.limits D.front 2 w
  have hm : 0 ≤ (D.X*(D.Y*P)).coeff w ∧
      (D.X*(D.Y*P)).coeff w ≤ (D.front.card:ℤ)*D.back.card := by
    simpa [X,Y] using pattern_interval (s:=D.front) (w:=w) (f:=pattern D.back^1*P)
      (fun u _ => pattern_range hb.limits D.back 1 (w-u))
  let A := P-D.Y*W
  have hh : ∀ u ∈ D.back, 0 ≤ (D.Y*A).coeff (w-u) ∧
      (D.Y*A).coeff (w-u) ≤ D.back.card := by
    intro u hu
    have h := (mem_filter.mp hu).2
    have he : ∀ v ∈ D.back, 0 ≤ A.coeff (w-u-v) ∧ A.coeff (w-u-v) ≤ 1 := by
      intro v hv
      have h' := (mem_filter.mp hv).2
      have := hy (w-u-v) (by omega)
      have := hb.limits (w-u-v)
      simp only [A,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
      omega
    simpa [Y] using pattern_interval he
  have hh' : 0 ≤ (D.Y^2*A).coeff w ∧ (D.Y^2*A).coeff w ≤ (D.back.card:ℤ)^2 := by
    simpa [pow_two,mul_assoc,Y] using pattern_interval hh
  unfold A at hh'
  rw [column,add_coeff]
  simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
  omega

theorem long_range {P : Poly} (hb : Binary P) (W : Poly) (n : ℕ) (w : ℤ) :
    0 ≤ (D.column P W (n+5)).coeff w ∧
    (D.column P W (n+5)).coeff w ≤ (D.U.card:ℤ)^n*(D.front.card:ℤ)^3 := by
  simpa [column,X,Ux] using pattern_range (pattern_range hb.limits D.front 3) D.U n w

theorem times_le (ht : D.t < D.s) (j i : ℕ) (hi : i ≤ j) :
    (j:ℤ)*D.t-i*D.s ≤ ((j-i:ℕ):ℤ)*D.t ∧ (j:ℤ)*D.t-i*D.t ≤ ((j-i:ℕ):ℤ)*D.t := by
  rw [Nat.cast_sub hi,sub_mul]
  exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg _)) _,le_rfl⟩

theorem third_cost (ht : D.t < D.s) (j i : ℕ) (hi : j-i=3) :
    |D.toll j i| ≤ (D.U.card:ℤ)+2*D.back.card := by
  have hh := D.times_le ht j i (by omega)
  rw [hi,Nat.cast_ofNat] at hh
  have := D.third_range D.cx_binary D.tail_c hh.1
  have := D.third_range D.J_binary (D.tail_j ht) hh.2
  rw [toll,hi,abs_le]
  omega

theorem fourth (ht : D.t < D.s) (j i : ℕ) (hi : j-i=4) :
    |D.toll j i| ≤ (D.U.card:ℤ)^2-D.front.card*D.back.card := by
  have hh := D.times_le ht j i (by omega)
  rw [hi,Nat.cast_ofNat] at hh
  have hl := D.fourth_range D.cx_binary D.tail_c hh.1
  have hr := D.fourth_range D.J_binary (D.tail_j ht) hh.2
  rw [toll,hi,abs_le,← D.card_split,Nat.cast_add]
  constructor <;> linarith

theorem long (j i n : ℕ) (hi : j-i=n+5) :
    |D.toll j i| ≤ (D.U.card:ℤ)^n*(D.front.card:ℤ)^3 := by
  have := D.long_range D.cx_binary D.sg n (j*D.t-i*D.s)
  have := D.long_range D.J_binary (D.V D.s) n (j*D.t-i*D.t)
  rw [toll,hi,abs_le]
  omega
end Table
end LightLabel
