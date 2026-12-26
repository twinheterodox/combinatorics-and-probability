module
public import ArrowTime.Aspect
public import ArrowTime.Optimum
@[expose] public section

/-! Least range for error at most one quarter. The thresholds work
simultaneously for every width from one through the length. -/
noncomputable section
open Filter
namespace ArrowTime

def ranges (w L : ℕ) : Set ℕ :=
  {r | 1 ≤ r ∧ r ≤ L ∧ ∃ m : Movie w L r, m.hidden fraction ∧ m.bayes ≤ 1/4}

theorem least_range :
    ∀ᶠ L : ℕ in atTop, ∀ w : ℕ, 1 ≤ w → w ≤ L →
      ∃ r, IsLeast (ranges w L) r ∧
        rangeCoefficient * rangeScale w L ≤ r ∧ (r:ℝ) ≤ (cutoff+1) * rangeScale w L := by
  obtain ⟨N,h⟩ := necessary_range fraction_pos
  filter_upwards [eventually_ge_atTop N,eventually_scale cutoff cutoff_pos,
    eventually_ge_atTop ⌈4 / fraction⌉₊] with L long fit size
  intro w hw shape
  let R := ⌈cutoff * rangeScale w L⌉₊
  have le : R ≤ L := Nat.ceil_le.mpr (fit w hw)
  have b : 1 ≤ rangeScale w L := le_max_left _ _
  have a : 1 ≤ cutoff * rangeScale w L := one_le_mul_of_one_le_of_one_le cutoff_floor b
  have re : cutoff * rangeScale w L ≤ R := Nat.le_ceil _
  have hr : 1 ≤ R := by exact_mod_cast a.trans re
  obtain ⟨m,_,hide,_,low⟩ := (optimum hw shape le size re).2
  have good : R ∈ ranges w L := ⟨hr,le,m,hide,low⟩
  have someRange : (ranges w L).Nonempty := ⟨R,good⟩
  classical
  let r := Nat.find someRange
  have least : IsLeast (ranges w L) r :=
    ⟨Nat.find_spec someRange,fun _ hx => Nat.find_min' someRange hx⟩
  obtain ⟨pos,_,x,hx,lx⟩ := least.1
  refine ⟨r,least,h w L r long hw pos x hx lx,?_⟩
  have smaller : (r:ℝ) ≤ R := by exact_mod_cast least.2 good
  exact smaller.trans ((Nat.ceil_lt_add_one (zero_le_one.trans a)).le.trans (by linarith))

theorem private_same_fraction :
    ∃ N : ℕ, ∀ (w L : ℕ), N ≤ L → 1 ≤ w → w ≤ L →
      ∃ r, IsLeast (privateRanges w L fraction) r ∧ fraction / 4 * L ≤ r ∧ r ≤ L :=
  private_threshold fraction_pos (fraction_small.trans (by norm_num))

end ArrowTime
