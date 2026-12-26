module
public import ArrowTime.Tower
public import ArrowTime.Fraction
public import ArrowTime.Budget
@[expose] public section

/-! Theorem 1, construction. All constants are independent of the rectangle. -/
noncomputable section
open Real
namespace ArrowTime
open Ladder
variable {w L r : ℕ}

def minimumRange := max 68 (divisor * Classical.choose cheap)
def hurdle := max (16 / tileRate) threshold
def exponentRate := min (tileRate / 16) gain

theorem minimumRange_big : 68 ≤ minimumRange := le_max_left _ _
theorem hurdle_pos : 0 < hurdle := threshold_pos.trans_le (le_max_right _ _)
theorem exponentRate_pos : 0 < exponentRate :=
  lt_min (div_pos tileRate_pos (by norm_num)) gain_pos

theorem wide_exponential (hw : 1 ≤ w) (wide : r ≤ w) (shape : w ≤ L)
    (hr : minimumRange ≤ r) (size : threshold * log L ≤ r*w) :
    ∃ a : Movie w L r, a.uniform ∧ a.hidden fraction ∧
      a.bayes ≤ exp (-(gain*r*w)) := by
  obtain ⟨h₁,h₂⟩ := Classical.choose_spec cheap
  obtain ⟨t,H,j,q,ht,P⟩ := pack h₁ (le_trans (le_max_right _ _) hr) wide shape
  have low := h₂ t ht
  obtain ⟨s,m,len,hide,block,charge⟩ := root low H j
  have a : Layout.extent s (scale H j H)*t ≤ w :=
    (Nat.mul_le_mul_right t len).trans P.fit
  have b : q*Layout.extent s (scale H j H)*(64*t) ≤ L :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q len)).trans P.along
  have le : Drawing.factor 8 (noise t) ≤ 1 :=
    low.sq.trans (pow_le_one₀ low.pos low.one)
  have big : 16 < t*t := lt_of_lt_of_le (by decide : 16 < 5*5)
    (Nat.mul_le_mul (h₁.trans ht) (h₁.trans ht))
  have long : 2 ≤ L := le_trans (by decide : 2 ≤ 68)
    (minimumRange_big.trans (hr.trans (wide.trans shape)))
  obtain ⟨x,u,h,c⟩ := block.movie (by unfold bits; omega)
    (by unfold scale; positivity) P.row a b P.tile big
    (affordable hw (hw.trans shape) (P.area m hide))
    (pow_nonneg low.pos 4) (noise_sq t) le
  exact ⟨x,u,h,c.trans ((mul_le_mul_of_nonneg_left charge (by positivity)).trans
    (P.error long size))⟩

theorem construction (hw : 1 ≤ w) (shape : w ≤ L) (hr : minimumRange ≤ r)
    (range : r ≤ L) (size : hurdle * log L ≤ r*w) :
    ∃ a : Movie w L r, a.uniform ∧ a.hidden fraction ∧
      a.bayes ≤ exp (-(exponentRate*r*w)) := by
  have nonneg : 0 ≤ log L := log_nonneg (by exact_mod_cast hw.trans shape)
  rcases le_total w r with h|h
  · obtain ⟨a,u,p,c⟩ := narrow_exponential fraction_pos fraction_small hw h
      (minimumRange_big.trans hr) range
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) nonneg).trans size)
    refine ⟨a,u,p,c.trans ?_⟩
    rw [exp_le_exp,neg_le_neg_iff]
    gcongr
    exact min_le_left _ _
  · obtain ⟨a,u,p,c⟩ := wide_exponential hw h shape hr
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) nonneg).trans size)
    refine ⟨a,u,p,c.trans ?_⟩
    rw [exp_le_exp,neg_le_neg_iff]
    gcongr
    exact min_le_right _ _

end ArrowTime
