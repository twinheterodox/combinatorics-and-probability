module

public import LightLabel.ThreeWeights

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem two_help {i : ℤ} (hp : 0 < D.b (i+D.t)) (hr : 0 < D.b (i+D.t-D.r)) :
    D.b i ≤ D.gain i := by
  apply D.profit
  apply one_lt_card.mpr
  exact ⟨0,mem_filter.mpr ⟨D.zero,by rwa [sub_zero]⟩,D.r,
    mem_filter.mpr ⟨D.r_mem,hr⟩,D.r_pos.ne⟩

theorem initial_profit (ha : 1/2 < D.a) : D.b D.t ≤ D.gain D.t := by
  obtain ⟨hp,hq,_⟩ := D.double_positive
  have hm := D.term D.zero (2*D.t)
  rw [sub_zero] at hm
  have hs := D.split_row (hp.trans_le hm)
  rw [show 2*D.t-D.t=D.t by ring,D.middle] at hs
  have hh := D.cap (2*D.t+D.r)
  have hv := D.term D.r_mem (2*D.t+D.r)
  rw [add_sub_cancel_right] at hv
  rw [show 2*D.t+D.r-D.t=D.t+D.r by ring,D.first_light] at hh
  have hx : D.row (2*D.t) ≠ D.b (2*D.t) := by
    nlinarith [D.wt.1]
  apply D.profit
  have hz : 0 ∈ D.help D.t := mem_filter.mpr ⟨D.zero,by rw [sub_zero,← two_mul];exact hp⟩
  by_contra! h
  apply hx
  unfold row
  rw [sum_eq_single_of_mem 0 D.zero,sub_zero]
  intro u hu hn
  by_contra hne
  have hu' : u ∈ D.help D.t := mem_filter.mpr ⟨hu,by
    rw [← two_mul];exact lt_of_le_of_ne (D.bounds _).1 (Ne.symm hne)⟩
  exact h.not_gt (one_lt_card.mpr ⟨_,hu',_,hz,hn⟩)

def trio : Finset ℤ := {D.t,D.t+D.r,D.t+2*D.r}

theorem earns (hq : D.U.card=4) (ha : 1/2 < D.a) :
    D.trio ⊆ D.S ∧ 2-D.a ≤ ∑ i ∈ D.trio, D.gain i := by
  have hn := D.next_light hq ha
  obtain ⟨hp,hv,hw⟩ := D.double_positive
  have hi := D.initial_profit ha
  have hj := D.two_help (i:=D.t+D.r) (by rw [show D.t+D.r+D.t=2*D.t+D.r by ring];exact hv)
    (by rw [show D.t+D.r+D.t-D.r=2*D.t by ring];exact hp)
  have hk := D.two_help (i:=D.t+2*D.r) (by rw [show D.t+2*D.r+D.t=2*D.t+2*D.r by ring];exact hw)
    (by rw [show D.t+2*D.r+D.t-D.r=2*D.t+D.r by ring];exact hv)
  have := D.r_pos
  constructor
  · intro i hh
    simp only [trio,mem_insert,mem_singleton] at hh
    rw [D.support]
    rcases hh with rfl|rfl|rfl <;> linarith [D.middle,D.first_light,D.wt.2]
  · rw [trio,sum_insert (by simp;omega),sum_pair (by omega)]
    linarith [D.middle,D.first_light]

theorem flip_gain (i : ℤ) : D.flip.gain i = D.gain (D.n-i) := by
  have he : (D.flip.help i).card = (D.help (D.n-i)).card := by
    apply card_bij' (fun u _ => D.m-u) (fun u _ => D.m-u)
    · intro u hu
      obtain ⟨hu,h⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨(D.flipped _).mp hu,?_⟩
      change 0 < D.b (D.n-(i+(D.m-D.t)-u)) at h
      rwa [show D.n-i+D.t-(D.m-u)=D.n-(i+(D.m-D.t)-u) by ring]
    · intro u hu
      obtain ⟨hu,h⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨(D.flipped _).mpr (by simpa),?_⟩
      change 0 < D.b (D.n-(i+(D.m-D.t)-(D.m-u)))
      rwa [show D.n-(i+(D.m-D.t)-(D.m-u))=D.n-i+D.t-u by ring]
    · intros;simp
    · intros;simp
  unfold gain
  rw [he]
  rfl
end Table
end LightLabel
