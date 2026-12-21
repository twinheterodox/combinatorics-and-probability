module

public import DiceCrossing.LetacValues.Sign

@[expose] public section
noncomputable section
namespace Letac.Golden
open Finset
variable {A B : Die} {x y z : ℤ} {a b c : ℝ} {m n u v : ℤ} {S : Finset ℤ}

/-- Two distinct inputs of the two indicated types contribute at least
two to the coordinate where their weights have coefficients 1 and n. -/
theorem two_inputs (hn : 1 ≤ n) (hy : y ∈ S) (hz : z ∈ S) (hne : y ≠ z)
    (he : B.weight y=b ∨ B.weight y=c) (hf : B.weight z=b ∨ B.weight z=c) :
    2 ≤ fst B S b c n := by
  have hi := nonneg B S b
  have hj := nonneg B S c
  have hk := le_mul_of_one_le_left hj hn
  unfold fst
  rcases he with he|he <;> rcases hf with hf|hf
  · have := twice hy hz hne he hf;omega
  · have := counted hy he;have := counted hz hf;omega
  · have := counted hy he;have := counted hz hf;omega
  · have := twice hy hz hne he hf;omega

namespace Table
variable (h : Table A B x a b c m n u v)
include h

theorem positive_m : 1 ≤ m := by
  by_contra! e
  have hm : m ≤ 0 := by omega
  have hv := h.zero_v hm
  obtain ⟨hn,hd⟩ := h.second_pos hm
  let Y := B.light.filter fun j ↦ B.weight j=b ∨ B.weight j=c
  have key (z : ℤ) : z ∈ Y ↔ 2 ≤ fst B (incoming A B x z) b c n := by
    constructor
    · intro hz
      obtain ⟨hz,he|he⟩ := mem_filter.mp hz
      · rw [(h.at_b hz he).2,hv];decide
      · rw [(h.at_c hz he).2,hv,zero_sub,neg_one_mul]
        omega
    · intro hf
      have hz : z ∈ B.light := by
        by_contra he
        have := (h.elsewhere he).2
        omega
      refine mem_filter.mpr ⟨hz,(h.toData.cases hz).resolve_left ?_⟩
      intro he
      rw [(h.at_a hz he).2,hv] at hf
      omega
  obtain ⟨hB,hy⟩ := h.first
  apply h.eq.no_cycle h.one hB (Y:=Y) (filter_subset ..) (mem_filter.mpr ⟨min'_mem ..,Or.inl hy⟩)
  · intro z d e hd he hne hd' he'
    obtain ⟨pd,qd⟩ := mem_filter.mp hd'
    obtain ⟨pe,qe⟩ := mem_filter.mp he'
    apply (key z).mpr
    exact two_inputs hn (y:=z-d) (z:=z-e)
      (mem_incoming.mpr ⟨pd,by rwa [show z-(z-d)=d by omega]⟩)
      (mem_incoming.mpr ⟨pe,by rwa [show z-(z-e)=e by omega]⟩)
      (by omega) qd qe
  · intro z hz
    have ht := (key z).mp hz
    let S := incoming A B x z
    have hp : 0 < copies B S b ∨ 0 < copies B S c := by
      by_contra! he
      have : copies B S c = 0 := le_antisymm he.2 (nonneg ..)
      change 2 ≤ copies B S b + n*copies B S c at ht
      rw [this,mul_zero] at ht
      omega
    rcases hp with hp|hp
    · obtain ⟨y,hy,he⟩ := exists_of_pos hp
      exact ⟨y,hy,mem_filter.mpr ⟨(mem_incoming.mp hy).1,Or.inl he⟩⟩
    · obtain ⟨y,hy,he⟩ := exists_of_pos hp
      exact ⟨y,hy,mem_filter.mpr ⟨(mem_incoming.mp hy).1,Or.inr he⟩⟩

theorem one_u : u=1 := by
  have pos := fst_nonneg (show 0 ≤ m by have := h.positive_m;omega) B
  obtain ⟨S,hs,_⟩ := h.has_a
  obtain ⟨T,ht,_⟩ := h.has_b
  have := hs ▸ pos S a c
  have := ht ▸ pos T a c
  have := h.nonzero
  omega

end Table
end Letac.Golden
