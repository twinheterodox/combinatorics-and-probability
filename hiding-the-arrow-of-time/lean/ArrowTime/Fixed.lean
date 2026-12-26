module
public import ArrowTime.Least
@[expose] public section

/-! Bounded range. The error envelope tends to zero, with witnesses
at every sufficiently large index. Only the necessity uses arbitrary
fixed fractions. The sufficient fraction works for every family. -/
noncomputable section
open Filter Real
namespace ArrowTime

def Works (w L : ℕ → ℕ) (R : ℕ) (α : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (nhds 0) ∧
    ∀ᶠ n in atTop, ∃ r, 1 ≤ r ∧ r ≤ R ∧ r ≤ L n ∧
      ∃ m : Movie (w n) (L n) r, m.hidden α ∧ m.bayes ≤ e n

def Thick (w L : ℕ → ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ * log (L n) ≤ w n

variable {w L : ℕ → ℕ} {R : ℕ} {α δ : ℝ}

theorem Works.necessary (a : Works w L R α) (ha : 0 < α)
    (long : Tendsto L atTop atTop) (hw : ∀ᶠ n in atTop, 1 ≤ w n) :
    1 ≤ R ∧ ∀ᶠ n in atTop, log (L n) < 4 * log 99 * R * w n := by
  obtain ⟨e,vanish,g⟩ := a
  obtain ⟨N,b⟩ := cost_of_advantage ha
  constructor
  · obtain ⟨_,_,hr,le,_⟩ := g.exists
    exact hr.trans le
  filter_upwards [long.eventually (eventually_ge_atTop N),hw,g,
    (tendsto_order.mp vanish).2 (1/4) (by norm_num)] with n hn pos h small
  obtain ⟨r,hr,le,_,m,hid,c⟩ := h
  have lg : 0 < log 99 := log_pos (by norm_num)
  exact (b _ _ _ hn pos hr m hid (c.trans small.le)).trans_le (by gcongr)

theorem Works.thick (a : Works w L R α) (ha : 0 < α)
    (long : Tendsto L atTop atTop) (hw : ∀ᶠ n in atTop, 1 ≤ w n) : Thick w L := by
  obtain ⟨hr,e⟩ := a.necessary ha long hw
  have lg : 0 < log 99 := log_pos (by norm_num)
  have hp : 0 < 4 * log 99 * R := by positivity
  exact ⟨_,inv_pos.mpr hp,e.mono fun _ hn => (inv_mul_le_iff₀ hp).mpr hn.le⟩

theorem sufficient (hd : 0 < δ) (hr : minimumRange ≤ R) (cost : hurdle ≤ R*δ)
    (long : Tendsto L atTop atTop) (shape : ∀ᶠ n in atTop, 1 ≤ w n ∧ w n ≤ L n)
    (bound : ∀ᶠ n in atTop, δ * log (L n) ≤ w n) :
    Works w L R fraction ∧
    ∀ᶠ n in atTop, ∃ m : Movie (w n) (L n) R, m.uniform ∧ m.hidden fraction ∧
      exponentRate*R*w n ≤ -log m.bayes ∧ m.bayes ≤ exp (-(exponentRate*R*w n)) := by
  have hR : 1 ≤ R := (by decide : 1 ≤ 68).trans (minimumRange_big.trans hr)
  have valid : ∀ᶠ n in atTop, R ≤ L n := long.eventually (eventually_ge_atTop R)
  have ok : ∀ᶠ n in atTop, ∃ m : Movie (w n) (L n) R, m.uniform ∧ m.hidden fraction ∧
      exponentRate*R*w n ≤ -log m.bayes ∧ m.bayes ≤ exp (-(exponentRate*R*w n)) := by
    filter_upwards [valid,shape,bound,long.eventually (eventually_ge_atTop ⌈4 / fraction⌉₊)]
      with n le hv b size
    apply exponent_achieved hv.1 hv.2 hr le _ size
    have p : 0 ≤ log (L n) := log_nonneg (by exact_mod_cast hR.trans le)
    exact (mul_le_mul_of_nonneg_right cost p).trans (by rw [mul_assoc]; gcongr)
  refine ⟨⟨fun n => exp (-(exponentRate*R*w n)),?_,?_⟩,ok⟩
  · have big : Tendsto (fun n => log (L n)) atTop atTop :=
      tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp long)
    have grow : Tendsto (fun n => (w n:ℝ)) atTop atTop :=
      tendsto_atTop_mono' _ bound (big.const_mul_atTop hd)
    have pos := exponentRate_pos
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (grow.const_mul_atTop (by positivity : 0 < exponentRate*R)))
  · filter_upwards [ok,valid] with n hn le
    obtain ⟨m,_,h,_,b⟩ := hn
    exact ⟨R,hR,le_rfl,le,m,h,b⟩

theorem width_iff (long : Tendsto L atTop atTop)
    (shape : ∀ᶠ n in atTop, 1 ≤ w n ∧ w n ≤ L n) :
    (∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ R, Works w L R α) ↔ Thick w L := by
  constructor
  · rintro ⟨α,ha,_,R,h⟩
    exact h.thick ha long (shape.mono fun _ hv => hv.1)
  rintro ⟨δ,hd,b⟩
  let R := max minimumRange ⌈hurdle/δ⌉₊
  have c : hurdle ≤ R*δ := (div_le_iff₀ hd).mp (Nat.ceil_le.mp (le_max_right _ _))
  exact ⟨fraction,fraction_pos,fraction_lt,R,(sufficient hd (le_max_left _ _) c long shape b).1⟩

end ArrowTime
