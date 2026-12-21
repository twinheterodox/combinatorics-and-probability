module

public import DiceCrossing.Letac.Subset

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {x y z : ℤ}

theorem uniform.two_interior (h : uniform A B) (ha : A.light = {x})
    (hb : B.light.Nonempty) (hi : inside B hb = {y,z}) :
    A.weight x * B.weight y + B.weight z = 1 := by
  have hy : y ∈ inside B hb := by simp [hi]
  obtain ⟨S,hS,hsub,hn,he⟩ := h.subset_equation ha hb (inside_light hy)
  have hsz : S = {z} := by
    have hs : ∀ i ∈ S, i = z := by
      intro i h'
      have hm := hsub h'
      rw [hi,mem_insert,mem_singleton] at hm
      exact hm.resolve_left fun e ↦ hn (e ▸ h')
    obtain ⟨j,hj⟩ := hS
    ext i
    rw [mem_singleton]
    exact ⟨hs i,fun e ↦ ((hs j hj).trans e.symm) ▸ hj⟩
  rwa [hsz,sum_singleton] at he

private theorem impossible_card (a : ℝ) (h₀ : 0 < a) (h₁ : a < 1)
    (n : ℕ) (he : (n : ℝ) = 1 + a ^ 3) : False := by
  have hlt : (1 : ℝ) < n := by rw [he]; exact lt_add_of_pos_right _ (pow_pos h₀ _)
  have hgt : (n : ℝ) < 2 := by
    rw [he]
    have h := mul_lt_mul_of_pos_right h₁ h₀
    have h' := mul_lt_mul_of_pos_right h₁ (mul_pos h₀ h₀)
    linarith
  have : 1 < n := by exact_mod_cast hlt
  have : n < 2 := by exact_mod_cast hgt
  omega

theorem no_one_four : excludes 1 4 := by
  intro A B h ha hb
  obtain ⟨x,hx⟩ := card_eq_one.mp ha
  have hB := card_pos.mp (show 0 < B.light.card by omega)
  have hc := inside_size hB (by omega)
  obtain ⟨y,z,_,hi⟩ := card_eq_two.mp (show (inside B hB).card = 2 by omega)
  have he := h.two_interior hx hB hi
  have he' := h.two_interior hx hB (hi.trans (pair_comm y z))
  obtain ⟨h₀,h₁⟩ := h.fraction (show x ∈ A.light by simp [hx])
  have hsame : B.weight y = B.weight z := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h₁.ne)
    linarith
  obtain ⟨S,_,hs,heq⟩ := h.lower_equation hx hB
  have hu : ∀ j ∈ S, (1 + A.weight x) * B.weight j = 1 := by
    intro j hj
    have h' := hs hj
    rw [hi,mem_insert,mem_singleton] at h'
    rcases h' with rfl|rfl <;> linarith
  have ht := sum_congr (s₁ := S) (s₂ := S) rfl hu
  rw [← mul_sum,heq,sum_const,nsmul_eq_mul,mul_one] at ht
  exact impossible_card _ h₀ h₁ S.card (by linarith)

theorem uniform.five (h : uniform A B) (ha : A.light.card = 1) : 5 ≤ B.light.card := by
  have := h.four ha
  have hn : B.light.card ≠ 4 := no_one_four A B h ha
  omega

end Letac
