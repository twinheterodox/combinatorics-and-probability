module

public import DiceCrossing.Letac.Correlation

@[expose] public section
noncomputable section
namespace Letac.Counts
open Finset

structure Pattern (l m n p q : ℝ) : Prop where
  balance : n = p + l*m
  thin : m^2 = m
  energy : n^2 = p + l^2*m
  last : (q+l*n)^2 = q + l^2*p + l^4*m

theorem gap {l u v f g : ℝ} (hl : 1 < l) (hv : 0 < v) (hf : 0 < f) (hg : 0 < g)
    (h : u*g=f*v+l*(f*g))
    (le : (f*v+l^2*(f*g))^2 ≤ f*g*(u*v+l^2*(f*v)+l^4*(f*g))) : False := by
  have hp := mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (zero_lt_one.trans hl) (sub_pos.mpr hl)) hf) hf) hv) hg
  linarith only [hp,le,congrArg (fun x ↦ f*v*x) h]

theorem impossible {U V F G K W : Finset ℤ} {l : ℝ} (hl : 1 < l)
    (hf : F.Nonempty) (hg : G.Nonempty) (hv : V.Nonempty)
    (h : covers U G 1 K) (h' : covers U G (-1) W)
    (q : covers U V 1 K) (q' : covers U V (-1) W)
    (p : covers F V 1 K) (m : covers F G 1 K) (m' : covers F G (-1) W)
    (steps : ∀ z ∈ K, Pattern l (tally F G 1 z) (tally U G 1 z)
      (tally F V 1 z) (tally U V 1 z)) : False := by
  have bal := sum_congr (s₂ := K) rfl (fun z hz ↦ (steps z hz).balance)
  rw [sum_add_distrib,← mul_sum,card_total h,card_total p,card_total m] at bal
  have ha : ∑ k ∈ K, tally U G 1 k * (tally F V 1 k + l*tally F G 1 k) =
      (F.card : ℝ)*V.card + l^2*((F.card : ℝ)*G.card) := by
    rw [← card_total p,← card_total m,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    rw [← (steps k hk).balance,← sq,(steps k hk).energy]
  have hb : ∑ k ∈ K, (tally F G 1 k)^2 = (F.card : ℝ)*G.card := by
    rw [← card_total m]
    exact sum_congr rfl fun k hk ↦ (steps k hk).thin
  have hc : ∑ k ∈ K, (tally U V 1 k + l*tally U G 1 k)^2 =
      (U.card : ℝ)*V.card + l^2*((F.card : ℝ)*V.card) + l^4*((F.card : ℝ)*G.card) := by
    rw [← card_total q,← card_total p,← card_total m,mul_sum,mul_sum,← sum_add_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun z hz ↦ (steps z hz).last
  have le := correlation_bound h h' q q' m m' l
  rw [ha,hb,hc] at le
  exact gap hl (Nat.cast_pos.mpr (card_pos.mpr hv)) (Nat.cast_pos.mpr (card_pos.mpr hf))
    (Nat.cast_pos.mpr (card_pos.mpr hg)) bal le

end Letac.Counts
