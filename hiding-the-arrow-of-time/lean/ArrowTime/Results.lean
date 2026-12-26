module
public import ArrowTime.Shapes
public import ArrowTime.LogWidth
@[expose] public section

/-! Public results. A general movie allows arbitrary independent measurable
seeds. Finite seeds suffice for all the existence statements. -/
noncomputable section
open Filter Real
namespace ArrowTime

/-- A strip estimate under just the fixed two-frame tests. Any number
of blocks covering the length works, including the least such number. -/
theorem strip_estimate {w L r k s m : ℕ} (a : GeneralMovie w L r)
    (read : FixedReads (fun x y => a.initial x * a.rule.transition x y) k)
    (small : 2*r*w*(s+2) ≤ k) (cover : L ≤ m*(2*r)) :
    let u := (99⁻¹ : ℝ)^(2*r*w)
    info (fun x y => a.initial x * a.rule.transition x y) ≤ 2*m*u⁻¹*(1-u)^s := by
  obtain ⟨b,init,eq,_,_⟩ := a.finite_model
  rw [← init,← eq] at read ⊢
  exact b.law.strip_bound read.pairBlind small cover

/-- Theorem 1(1). The length threshold is uniform in width and range. -/
theorem lower_bound {α : ℝ} (ha : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ w r : ℕ, 1 ≤ w → w ≤ L → 1 ≤ r → r ≤ L →
      ∀ m : GeneralMovie w L r, m.hidden α → exp (-(C*r*w)) ≤ m.bayes := by
  refine ⟨_,lowerConstant_pos α,?_⟩
  filter_upwards [eventually_ge_atTop ⌈4/α⌉₊] with L hl
  intro w r hw _ hr range m h
  simpa only [neg_mul] using m.lower ha hl hw hr range h

theorem chance {α θ : ℝ} (ha : 0 < α) (ht : θ < 1) (w L r : ℕ → ℕ)
    (a : ∀ n, GeneralMovie (w n) (L n) (r n)) (long : Tendsto L atTop atTop)
    (conditions : ∀ᶠ n in atTop, 1 ≤ w n ∧ 1 ≤ r n ∧ (a n).hidden α ∧
      2 * (r n : ℝ) * w n * log 99 ≤ θ * log (L n)) :
    Tendsto (fun n => (a n).bayes) atTop (nhds (1/2)) := by
  exact GeneralMovie.chance_limit ha ht w L r a long conditions

/-- Theorem 1(2). The same viewing fraction is used throughout. -/
theorem construction_bound :
    0 < fraction ∧ fraction < 1 ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∃ R : ℕ, 1 ≤ R ∧ ∀ w L r : ℕ, 1 ≤ w → w ≤ L → R ≤ r → r ≤ L →
        C * log L ≤ r*w → ∃ m : Movie w L r, m.uniform ∧ m.hidden fraction ∧
          m.bayes ≤ exp (-(c*r*w)) := by
  exact ⟨fraction_pos,fraction_lt,_,_,exponentRate_pos,hurdle_pos,minimumRange,
    (by decide : 1 ≤ 68).trans minimumRange_big,fun _ _ _ => construction⟩

theorem optimal_exponent :
    ∃ c C A : ℝ, 0 < c ∧ 0 < C ∧ 0 < A ∧ ∀ᶠ L : ℕ in atTop,
      ∀ w r : ℕ, 1 ≤ w → w ≤ L → r ≤ L → A * rangeScale w L ≤ r →
        (∀ a : GeneralMovie w L r, a.hidden fraction → -log a.bayes ≤ C*r*w) ∧
        (∃ m : Movie w L r, m.uniform ∧ m.hidden fraction ∧
          c*r*w ≤ -log m.bayes ∧ m.bayes ≤ 1/4) := by
  refine ⟨_,_,_,exponentRate_pos,lowerConstant_pos fraction,cutoff_pos,?_⟩
  filter_upwards [eventually_ge_atTop ⌈4 / fraction⌉₊] with L long
  exact fun _ _ hw shape le reach => optimum hw shape le long reach

theorem least_shared_range :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ w : ℕ, 1 ≤ w → w ≤ L →
      ∃ r, IsLeast (ranges w L) r ∧ c * rangeScale w L ≤ r ∧ (r:ℝ) ≤ C * rangeScale w L := by
  exact ⟨_,cutoff+1,rangeCoefficient_pos,add_pos cutoff_pos zero_lt_one,least_range⟩

theorem bounded_range {w L : ℕ → ℕ} (long : Tendsto L atTop atTop)
    (shape : ∀ᶠ n in atTop, 1 ≤ w n ∧ w n ≤ L n) :
    (∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ R, Works w L R α) ↔ Thick w L := by
  exact width_iff long shape

theorem thin_family {α : ℝ} (ha : 0 < α) {R : ℕ} (hR : 1 ≤ R)
    (w L r : ℕ → ℕ) (m : ∀ n, GeneralMovie (w n) (L n) (r n))
    (long : Tendsto L atTop atTop)
    (valid : ∀ᶠ n in atTop, 1 ≤ w n ∧ 1 ≤ r n ∧ r n ≤ R ∧ (m n).hidden α)
    (small : ¬ Thick w L) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (fun n => (m (f n)).bayes) atTop (nhds (1/2)) := by
  exact thin_subsequence ha hR w L r m long valid small

def ExponentAt (w L R : ℕ) (c C x : ℝ) : Prop :=
  (∀ r : ℕ, 1 ≤ r → r ≤ R → ∀ m : GeneralMovie w L r, m.hidden fraction →
    -log m.bayes ≤ C * x) ∧
  ∃ m : Movie w L R, m.uniform ∧ m.hidden fraction ∧ c*x ≤ -log m.bayes

theorem width_exponent {w L : ℕ → ℕ} (long : Tendsto L atTop atTop)
    (shape : ∀ᶠ n in atTop, 1 ≤ w n ∧ w n ≤ L n) (wide : Thick w L) :
    ∃ R, 1 ≤ R ∧ Works w L R fraction ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n in atTop, R ≤ L n ∧ ExponentAt (w n) (L n) R c C (w n) := by
  obtain ⟨R,h,a,b⟩ := fixed_exponent long shape wide
  have p : 0 < (R:ℝ) := by positivity
  exact ⟨R,h,a,_,_,mul_pos exponentRate_pos p,mul_pos (lowerConstant_pos fraction) p,b⟩

theorem square_order :
    ∃ R, 1 ≤ R ∧ Works id id R fraction ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ L : ℕ in atTop, R ≤ L ∧ ExponentAt L L R c C (√((L:ℝ)*L)) := by
  obtain ⟨R,h,a,b⟩ := square_exponent
  have p : 0 < (R:ℝ) := by positivity
  exact ⟨R,h,a,_,_,mul_pos exponentRate_pos p,mul_pos (lowerConstant_pos fraction) p,b⟩

theorem logarithmic_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ w L : ℕ → ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Tendsto L atTop atTop → (∀ᶠ n in atTop, 1 ≤ w n ∧ w n ≤ L n) →
      Tendsto (fun n => (w n:ℝ) / log (L n)) atTop (nhds δ) →
        (∀ α : ℝ, 0 < α → ∀ R, Works w L R α → c / δ ≤ R) ∧
        (∃ R, Works w L R fraction ∧ (R:ℝ) ≤ C / δ) := by
  have lg : 0 < log 99 := log_pos (by norm_num)
  exact ⟨(8*log 99)⁻¹,_,by positivity,add_pos logCost_pos zero_lt_one,
    fun _ _ _ => logarithmic_width⟩

/-- Proposition 10. Arbitrary old neighborhoods remain available. -/
theorem private_seeds :
    (∀ w L r : ℕ, ∀ m : GeneralMovie w L r, m.rule.Private → m.hidden fraction →
      m.bayes < 1/2 → fraction * L < 2*(r:ℝ)+1) ∧
    (∀ w L : ℕ, w ≤ L → 34 ≤ w*L → ∃ m : PrivateMovie w L L,
      m.initial = (fun _ => uniformMass (Frame w L)) ∧ m.hidden fraction ∧
      m.bayes ≤ exp (-((w:ℝ) * L) / 128)) ∧
    (∃ N : ℕ, ∀ w L : ℕ, N ≤ L → 1 ≤ w → w ≤ L →
      ∃ r, IsLeast (privateRanges w L fraction) r ∧ fraction / 4 * L ≤ r ∧ r ≤ L) := by
  exact ⟨fun _ _ _ m => m.private_obstruction,fun _ _ =>
    private_construction fraction_pos (fraction_small.trans (by norm_num)),private_same_fraction⟩

end ArrowTime
