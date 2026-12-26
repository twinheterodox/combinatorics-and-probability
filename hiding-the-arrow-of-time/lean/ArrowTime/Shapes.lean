module
public import ArrowTime.Fixed
@[expose] public section

/-! Matching bounds for the fixed-range exponent, with the square
written in terms of the total number of sites. -/
noncomputable section
open Filter Real
namespace ArrowTime

def OptimalAt (w L R : ℕ) (x : ℝ) : Prop :=
  (∀ r : ℕ, 1 ≤ r → r ≤ R → ∀ m : GeneralMovie w L r, m.hidden fraction →
    -log m.bayes ≤ lowerConstant fraction * R * x) ∧
  ∃ m : Movie w L R, m.uniform ∧ m.hidden fraction ∧ exponentRate*R*x ≤ -log m.bayes

theorem fixed_exponent {w L : ℕ → ℕ} (long : Tendsto L atTop atTop)
    (shape : ∀ᶠ n in atTop, 1 ≤ w n ∧ w n ≤ L n) (wide : Thick w L) :
    ∃ R, 1 ≤ R ∧ Works w L R fraction ∧
      ∀ᶠ n in atTop, R ≤ L n ∧ OptimalAt (w n) (L n) R (w n) := by
  obtain ⟨δ,hd,b⟩ := wide
  let R := max minimumRange ⌈hurdle/δ⌉₊
  have h : minimumRange ≤ R := le_max_left _ _
  have a : 1 ≤ R := (by decide : 1 ≤ 68).trans (minimumRange_big.trans h)
  have c : hurdle ≤ R*δ := (div_le_iff₀ hd).mp (Nat.ceil_le.mp (le_max_right _ _))
  obtain ⟨works,high⟩ := sufficient hd h c long shape b
  refine ⟨R,a,works,?_⟩
  filter_upwards [high,shape,long.eventually (eventually_ge_atTop R),
    long.eventually (eventually_ge_atTop ⌈4 / fraction⌉₊)] with n good hs le size
  obtain ⟨x,u,hid,rate,_⟩ := good
  refine ⟨le,?_,x,u,hid,rate⟩
  intro r hr hR m hidden
  have e := log_le_log (exp_pos _) (m.lower fraction_pos size hs.1 hr (hR.trans le) hidden)
  rw [log_exp] at e
  have := lowerConstant_pos fraction
  exact (show -log m.bayes ≤ lowerConstant fraction*r*w n by linarith).trans (by gcongr)

theorem square_exponent :
    ∃ R, 1 ≤ R ∧ Works id id R fraction ∧
      ∀ᶠ L : ℕ in atTop, R ≤ L ∧ OptimalAt L L R (√((L:ℝ)*L)) := by
  have shape : ∀ᶠ n : ℕ in atTop, 1 ≤ id n ∧ id n ≤ id n :=
    (eventually_ge_atTop 1).mono fun _ hn => ⟨hn,le_rfl⟩
  have wide : Thick id id := ⟨1,zero_lt_one,eventually_log 1 zero_lt_one⟩
  obtain ⟨R,a,b,g⟩ := fixed_exponent tendsto_id shape wide
  refine ⟨R,a,b,?_⟩
  filter_upwards [g] with n hn
  rw [← sq,sqrt_sq (by positivity)]
  exact hn

end ArrowTime
