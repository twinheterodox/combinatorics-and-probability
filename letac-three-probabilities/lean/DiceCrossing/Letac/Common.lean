module

public import DiceCrossing.Letac.Rigid

@[expose] public section
noncomputable section
namespace Letac.Counts
open Finset
variable {A B : Die} {a b : ℝ}

theorem minimum_tally (ua : A.light.Nonempty) (ub : B.light.Nonempty) :
    tally A.light B.light 1 (A.light.min' ua + B.light.min' ub) = 1 := by
  rw [natural]
  have h : ((A.light ×ˢ B.light).filter fun t ↦
      t.1+t.2 = A.light.min' ua + B.light.min' ub) = {(A.light.min' ua,B.light.min' ub)} := by
    ext ⟨i,j⟩
    rw [mem_filter,mem_product,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hi,hj⟩,hij⟩
      change i+j = _ at hij
      have := A.light.min'_le i hi
      have := B.light.min'_le j hj
      omega
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨min'_mem _ ua,min'_mem _ ub⟩,rfl⟩
  rw [h,card_singleton,Nat.cast_one]

theorem choose_end (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hab : a+b=1)
    (n p q : ℕ) (h : q + b*(n : ℝ) + (a*p+a*b*1) = 1) :
    (2 ≤ n ∧ a*b+n*b = 1) ∨ (2 ≤ p ∧ b*a+p*a = 1) := by
  have hn := mul_nonneg hb.1.le (Nat.cast_nonneg (α := ℝ) n)
  have hp := mul_nonneg ha.1.le (Nat.cast_nonneg (α := ℝ) p)
  have hv := mul_pos ha.1 hb.1
  by_cases hq : q = 0
  · subst q
    rw [Nat.cast_zero] at h
    by_cases he : n = 0
    · subst n
      rw [Nat.cast_zero] at h
      right
      refine ⟨?_,by linarith⟩
      by_contra! hle
      have hx : (p : ℝ) ≤ 1 := by exact_mod_cast (show p ≤ 1 by omega)
      linarith only [h,hab,mul_lt_of_lt_one_left hb.1 ha.2,mul_le_of_le_one_right ha.1.le hx]
    · have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hz : p = 0 := by
        by_contra hne
        have hp' : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
        linarith only [h,hab,hv,mul_le_mul_of_nonneg_left hn' hb.1.le,
          mul_le_mul_of_nonneg_left hp' ha.1.le]
      subst p
      rw [Nat.cast_zero] at h
      left
      refine ⟨?_,by linarith⟩
      by_contra! hle
      have hx : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
      linarith only [h,hab,mul_lt_of_lt_one_right ha.1 hb.2,mul_le_of_le_one_right hb.1.le hx]
  · have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    linarith

/-- If each die has at most one probability below its maximum, both are fair. -/
theorem common (h : uniform A B)
    (hA : ∀ i ∈ A.light, A.p i = a) (hB : ∀ j ∈ B.light, B.p j = b) :
    A.fair ∧ B.fair := by
  by_cases hf : A.fair
  · exact ⟨hf,h.fair_iff.mp hf⟩
  have ua := card_pos.mp (Nat.pos_of_ne_zero (mt A.fair_iff.mpr hf))
  have ub := card_pos.mp (Nat.pos_of_ne_zero (mt B.fair_iff.mpr (mt h.fair_iff.mpr hf)))
  let x := A.light.min' ua
  let y := B.light.min' ub
  have hx : x ∈ A.light := min'_mem ..
  have hy : y ∈ B.light := min'_mem ..
  have hu (i) (hi : i ∈ A.light) : A.weight i = A.weight x := by
    rw [Die.weight,Die.weight,hA i hi,hA x hx]
  have hv (j) (hj : j ∈ B.light) : B.weight j = B.weight y := by
    rw [Die.weight,Die.weight,hB j hj,hB y hy]
  have hn : (pairs A B (x+y)).Nonempty :=
    ⟨(x,y),mem_pairs.mpr ⟨light_sub A hx,light_sub B hy,rfl⟩⟩
  have hab : A.weight x + B.weight y = 1 := h.endpoint ua ub true
  have hm := (mass_split h hu hv _).trans (h.normalized hn)
  rw [minimum_tally ua ub,natural,natural,natural] at hm
  have ha := h.fraction hx
  have hb := h.swap.fraction hy
  exfalso
  rcases choose_end ha hb hab _ _ _ hm with ⟨hl,he⟩|⟨hl,he⟩
  · exact rigid h ua ub hu hv hb hab hl he
  · exact rigid h.swap ub ua hv hu ha ((add_comm ..).trans hab) hl he

end Letac.Counts
