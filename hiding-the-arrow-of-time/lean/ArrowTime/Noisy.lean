module
public import ArrowTime.Exchange
@[expose] public section

/-! The independent final flips, including the effect of adding a mask and
permuting coordinates. The clean vector can have any finite sampling law. -/

noncomputable section
open Finset
namespace ArrowTime

variable {I Ω : Type} [Fintype I] [Fintype Ω]

def noiseLaw (x y : I → Bool) : ℝ := ∏ i, channel (x i) (y i)

theorem channel_bounds (b c : Bool) : 1/100 ≤ channel b c ∧ channel b c ≤ 99/100 := by
  cases b <;> cases c <;> norm_num [channel]

theorem noiseLaw_bounds (x y : I → Bool) :
    (1/100 : ℝ)^Fintype.card I ≤ noiseLaw x y ∧
      noiseLaw x y ≤ (99/100 : ℝ)^Fintype.card I := by
  unfold noiseLaw
  constructor
  · rw [← card_univ, ← prod_const]
    exact prod_le_prod₀ (by intros; norm_num) fun i _ => (channel_bounds _ _).1
  · rw [← card_univ, ← prod_const]
    exact prod_le_prod₀ (fun i _ => le_trans (by norm_num) (channel_bounds _ _).1)
      fun i _ => (channel_bounds _ _).2

theorem noiseLaw_total [DecidableEq I] (x : I → Bool) : ∑ y, noiseLaw x y = 1 := by
  unfold noiseLaw
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (fun i b => channel (x i) b)]
  apply prod_eq_one
  intro i _
  rw [Fintype.sum_bool]
  cases h : x i <;> norm_num [channel]

theorem noiseLaw_mask (m x y : I → Bool) :
    noiseLaw (maskPerm m x) (maskPerm m y) = noiseLaw x y := by
  apply prod_congr rfl
  intro i _
  simp only [maskPerm_apply]
  cases m i <;> cases x i <;> cases y i <;> rfl

def noisy (ν : Ω → ℝ) (clean : Ω → I → Bool) (y : I → Bool) : ℝ :=
  ∑ a, ν a * noiseLaw (clean a) y

variable (ν : Ω → ℝ) (clean : Ω → I → Bool)

theorem noisy_total [DecidableEq I] (h : ∑ a, ν a = 1) : ∑ y, noisy ν clean y = 1 := by
  unfold noisy
  rw [sum_comm]
  simp_rw [← mul_sum, noiseLaw_total, mul_one]
  exact h

theorem noisy_bounds (h : ∑ a, ν a = 1) (hn : ∀ a, 0 ≤ ν a) (y : I → Bool) :
    (1/100 : ℝ)^Fintype.card I ≤ noisy ν clean y ∧
    noisy ν clean y ≤ (99/100 : ℝ)^Fintype.card I := by
  constructor
  · calc
      _ = ∑ a, ν a * (1/100 : ℝ)^Fintype.card I := by rw [← sum_mul, h, one_mul]
      _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (noiseLaw_bounds (clean a) y).1 (hn a)
  · calc
      _ ≤ ∑ a, ν a * (99/100 : ℝ)^Fintype.card I := sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (noiseLaw_bounds (clean a) y).2 (hn a)
      _ = _ := by rw [← sum_mul, h, one_mul]

namespace LayerSwap

variable {w L k : ℕ} (p : LayerSwap w L) (sample : Ω → Frame w L)

theorem noiseLaw_act (x y : Frame w L) : noiseLaw (p.act x) (p.act y) = noiseLaw x y :=
  Equiv.prod_comp p.site (fun i => channel (x i) (y i))

def CleanMasks (k : ℕ) : Prop :=
  ∀ S : Finset (Site w L), S.card ≤ k →
    ∃ (m : Frame w L) (e : Equiv.Perm Ω), (∀ i ∈ S, m i = false) ∧
      (∀ a, ν (e a) = ν a) ∧ ∀ a, sample (e a) = maskPerm m (p.act (sample a))

theorem noisy_masks (masks : p.CleanMasks ν sample k) :
    p.HasMasks (noisy ν sample) k := by
  intro S b
  obtain ⟨m,e,hm,he,hc⟩ := masks S b
  refine ⟨m,hm,fun z => ?_⟩
  unfold noisy
  refine Fintype.sum_equiv e _ _ fun a => ?_
  rw [he, hc, noiseLaw_mask, p.noiseLaw_act]

theorem blind_noisy (masks : p.CleanMasks ν sample k) :
    Blind (fun _ => uniformMass (Frame w L)) (p.kernel (noisy ν sample)) k :=
  p.blind _ (p.noisy_masks ν sample masks)

end LayerSwap
end ArrowTime
