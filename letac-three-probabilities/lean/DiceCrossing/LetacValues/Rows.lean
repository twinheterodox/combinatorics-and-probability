module

public import DiceCrossing.LetacValues.Multiplicities

@[expose] public section
noncomputable section
namespace Letac.Golden.Table
open Finset
variable {A B : Die} {x y z : ℤ} {a b c : ℝ} {m n u v : ℤ}
  (h : Table A B x a b c m n u v)
include h

theorem light_row {i j : ℤ} (hz : z ∈ B.light)
    (e : 1-a*B.weight z = (i:ℝ)*a + j*b) :
    fst B (incoming A B x z) a c m = i ∧ fst B (incoming A B x z) b c n = j := by
  have ht := h.eq.incoming_one h.one hz
  rw [h.label,h.toData.measure (S:=incoming A B x z) (filter_subset ..)] at ht
  apply h.toData.unique
  linarith

theorem at_a (hz : z ∈ B.light) (he : B.weight z = a) :
    fst B (incoming A B x z) a c m = u ∧ fst B (incoming A B x z) b c n = v :=
  h.light_row hz (by rw [he,h.aa])

theorem at_b (hz : z ∈ B.light) (he : B.weight z = b) :
    fst B (incoming A B x z) a c m = 1-u ∧ fst B (incoming A B x z) b c n = 2-v := by
  apply h.light_row hz
  rw [he]
  push_cast
  linear_combination -h.aa - (a+2)*h.total

theorem at_c (hz : z ∈ B.light) (he : B.weight z = c) :
    fst B (incoming A B x z) a c m = 1-m+u*(m-n) ∧
    fst B (incoming A B x z) b c n = 1+(v-1)*(m-n) := by
  apply h.light_row hz
  rw [he,h.coords]
  push_cast
  linear_combination ((m:ℝ)-n)*h.aa + ((m:ℝ)-n-1-a*n)*h.total

theorem elsewhere (hz : z ∉ B.light) :
    fst B (incoming A B x z) a c m ≤ 1 ∧ fst B (incoming A B x z) b c n ≤ 1 := by
  let S := incoming A B x z
  let i := fst B S a c m
  let j := fst B S b c n
  have he := h.eq.row_zero_or_one (x+z)
  rw [h.eq.incoming_total h.one,h.label,h.eq.swap.coeff z hz,
    h.toData.measure (S:=S) (filter_subset ..)] at he
  change a * B.indicator z + (i*a+j*b) = 0 ∨ a * B.indicator z + (i*a+j*b) = 1 at he
  have solve (p q : ℤ) (ep : p ≤ 1) (eq : q ≤ 1) (e : i*a+j*b=(p:ℝ)*a+q*b) : i ≤ 1 ∧ j ≤ 1 := by
    obtain ⟨e₁,e₂⟩ := h.toData.unique e
    exact ⟨e₁.trans_le ep,e₂.trans_le eq⟩
  change i ≤ 1 ∧ j ≤ 1
  rcases B.indicator_cases z with ht|ht <;> rw [ht] at he <;> rcases he with e|e
  · apply solve 0 0 (by decide) (by decide);push_cast;linarith
  · apply solve 1 1 le_rfl le_rfl;push_cast;linarith [h.total]
  · apply solve (-1) 0 (by decide) (by decide);push_cast;linarith
  · apply solve 0 1 (by decide) le_rfl;push_cast;linarith [h.total]

theorem has_a : ∃ S, fst B S a c m = u ∧ fst B S b c n = v := by
  obtain ⟨z,hz,he⟩ := h.toData.present (d:=a) (Or.inl rfl)
  exact ⟨_,h.at_a hz he⟩

theorem has_b : ∃ S, fst B S a c m = 1-u ∧ fst B S b c n = 2-v := by
  obtain ⟨z,hz,he⟩ := h.toData.present (d:=b) (Or.inr (Or.inl rfl))
  exact ⟨_,h.at_b hz he⟩

end Letac.Golden.Table
