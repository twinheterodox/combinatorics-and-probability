module

public import DiceCrossing.Letac.TwoThree

@[expose] public section
noncomputable section
namespace Letac
open Finset

namespace TwoThree
variable {A B : Die} {x X y Y r : ℤ} (s : TwoThree A B x X y Y r)
include s

theorem strict : A.weight x < B.weight r ∧ B.weight y < B.weight r := by
  have ha := s.unif.fraction s.hx
  have hb := s.unif.swap.fraction s.hy
  have he := s.top.2
  rw [s.equal_weights.2] at he
  constructor <;> linarith [s.left,mul_lt_of_lt_one_right ha.1 hb.2,
    mul_lt_of_lt_one_left hb.1 ha.2]

theorem lower_unit : A.indicator (x+y-r) = 1 := by
  have he := s.equation s.hx s.hy
  have hu := s.xa
  have hv := s.yr
  have hw := s.ry
  have hn : x+y-X ∉ B.light := by rw [s.bl];simp only [mem_insert,mem_singleton];omega
  rw [show x+y-x=y by omega,show x+y-y=x by omega,Die.coeff_light s.hy,
    Die.indicator_light s.hx,s.unif.swap.coeff _ hn,s.equal_weights.1,s.equal_weights.2] at he
  have hd := s.bottom.2
  rw [s.equal_weights.1] at hd
  rcases A.indicator_cases (x+y-r) with e|e
  · rw [e] at he
    have ha := s.unif.fraction s.hx
    have hb := s.unif.swap.fraction s.hy
    rcases B.indicator_cases (x+y-X) with f|f <;>
      rcases A.indicator_cases (x+y-Y) with g|g <;> rw [f,g] at he <;>
        linarith [s.strict.1,s.strict.2,s.left,mul_pos ha.1 hb.1]
  · exact e

theorem interior : A.weight x * B.weight r = B.weight y := by
  have he := s.equation s.hx s.hr
  have hu := s.xa
  have hv := s.yr
  have hw := s.ry
  have hp : x+r-X ≠ y := by
    intro e
    have := s.bottom.1
    rw [show X+y-r=x by omega,Die.indicator_light s.hx] at this
    exact zero_ne_one this
  have hn : x+r-X ∉ B.light := by rw [s.bl];simp only [mem_insert,mem_singleton];omega
  rw [show x+r-x=r by omega,show x+r-r=x by omega,Die.coeff_light s.hr,
    Die.indicator_light s.hx,s.a0 _ s.hr,s.unif.swap.coeff _ hn,s.equal_weights.1,
    s.equal_weights.2] at he
  have ha := s.unif.fraction s.hx
  have hb := s.unif.swap.fraction s.hy
  have hc := s.unif.swap.fraction s.hr
  rcases B.indicator_cases (x+r-X) with f|f <;>
    rcases A.indicator_cases (x+r-Y) with g|g <;> rw [f,g] at he <;>
      linarith [s.left,mul_pos ha.1 hc.1,mul_lt_of_lt_one_right ha.1 hc.2]

theorem min_coeff (j : ℤ) : B.coeff j = 0 ∨ B.weight y ≤ B.coeff j := by
  by_cases h : j ∈ B.light
  · rw [Die.coeff_light h]
    right
    rw [s.bl,mem_insert,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact le_rfl
    · exact s.strict.2.le
    · exact s.equal_weights.2.ge
  · rw [s.unif.swap.coeff _ h]
    rcases B.indicator_cases j with e|e
    · exact Or.inl e
    · exact Or.inr (e.symm ▸ (s.unif.swap.fraction s.hy).2.le)

theorem gap (j : ℤ) : A.weight x * B.coeff j = 0 ∨
    1 < 2 * B.weight y + A.weight x * B.coeff j := by
  rcases s.min_coeff j with he|he
  · exact Or.inl (by rw [he,mul_zero])
  · right
    have ha := s.unif.fraction s.hx
    have hb := s.unif.swap.fraction s.hy
    have hh := s.bottom.2
    rw [s.equal_weights.1] at hh
    linarith [mul_le_mul_of_nonneg_left he ha.1.le,s.left,s.interior,
      mul_lt_of_lt_one_left hb.1 ha.2,mul_lt_of_lt_one_right ha.1 (s.unif.swap.fraction s.hr).2,
      mul_lt_mul_of_pos_left s.strict.1 ha.1,congrArg (A.weight x * ·) s.left]

theorem contradiction : False := by
  let z := x + Y - r + y
  have ht : A.indicator (z-y) = 1 := by rw [show z-y=x+Y-r by omega];exact s.top.1
  have hl : A.indicator (z-Y) = 1 := by rw [show z-Y=x+y-r by omega];exact s.lower_unit
  have he := s.unif.row_zero_or_one z
  rw [s.unif.expand,s.al,s.bl,sum_pair s.xa.ne,
    sum_insert (by simp [s.yr.ne,(s.yr.trans s.ry).ne]),sum_pair s.ry.ne,ht,hl,
    s.equal_weights.1,s.equal_weights.2,one_mul] at he
  have ha := s.unif.fraction s.hx
  have hb := s.unif.swap.fraction s.hy
  have hc := s.unif.swap.fraction s.hr
  have hpos : 0 ≤ A.weight x * B.coeff (z-x) := by
    rcases s.min_coeff (z-x) with e|e
    · simp [e]
    · exact (mul_pos ha.1 (hb.1.trans_le e)).le
  have hpos' : 0 ≤ A.weight x * B.coeff (z-X) := by
    rcases s.min_coeff (z-X) with e|e
    · simp [e]
    · exact (mul_pos ha.1 (hb.1.trans_le e)).le
  have hlt := mul_lt_of_lt_one_right ha.1 hc.2
  have ht' : 2 * B.weight y < 1 := by linarith [s.left,s.interior]
  rcases A.indicator_cases (z-r) with f|f <;> rw [f] at he
  · rcases he with e|e
    · linarith
    rcases s.gap (z-x) with g|g <;> rcases s.gap (z-X) with k|k <;> linarith
  · rcases he with e|e <;> linarith [s.strict.1,s.left]

end TwoThree

theorem no_two_three : excludes 2 3 := by
  intro A B h ha hb
  obtain ⟨_,_,_,_,_,s⟩ := setup23 h ha hb
  exact s.contradiction

theorem through_five (A B : Die) (h : uniform A B)
    (hs : A.light.card + B.light.card ≤ 5) : A.fair ∧ B.fair := by
  have ha := small no_two_three A B h hs
  exact ⟨ha,h.fair_iff.mp ha⟩

end Letac
