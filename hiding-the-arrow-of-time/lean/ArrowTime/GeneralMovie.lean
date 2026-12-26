module
public import ArrowTime.GeneralRule
public import ArrowTime.PrivateRange
public import ArrowTime.Necessity
@[expose] public section

/-! Application of finite quadrature to the two converses. -/

noncomputable section
open Filter Real
namespace ArrowTime

structure GeneralMovie (w L r : ℕ) where
  S : Site w L → Type
  [spaces : ∀ i, MeasurableSpace (S i)]
  rule : GeneralRule S r
  initial : Frame w L → ℝ
  nonneg : ∀ x, 0 ≤ initial x
  total : ∑ x, initial x = 1
  stationary : ∀ y, ∑ x, initial x * rule.transition x y = initial y

attribute [instance] GeneralMovie.spaces

variable {w L r k : ℕ} {α θ : ℝ}
namespace GeneralMovie
variable (m : GeneralMovie w L r)

def bayes := error (fun x y => m.initial x * m.rule.transition x y)
def hidden (α : ℝ) := Blind m.initial m.rule.transition ⌊α*w*L⌋₊

theorem finite_model :
    ∃ a : Movie w L r, a.initial = m.initial ∧ a.rule.transition = m.rule.transition ∧
       a.bayes = m.bayes ∧ (∀ β, a.hidden β ↔ m.hidden β) := by
  obtain ⟨d,hd⟩ := m.rule.represent
  let a : Movie w L r :=
    { S := fun i => Fin (d i).n
      rule := m.rule.restrictSeeds d
      initial := m.initial
      law := ⟨m.nonneg,m.total,by rw [hd]; exact m.stationary⟩ }
  refine ⟨a,rfl,hd,?_,?_⟩
  · unfold Movie.bayes SharedRule.joint bayes
    rw [show a.rule.transition = m.rule.transition from hd]
  intro β
  unfold Movie.hidden hidden
  rw [show a.rule.transition = m.rule.transition from hd]

theorem lower (ha : 0 < α) (long : ⌈4 / α⌉₊ ≤ L) (hw : 1 ≤ w) (hr : 1 ≤ r)
    (range : r ≤ L) (h : m.hidden α) : exp (-lowerConstant α * r * w) ≤ m.bayes := by
  obtain ⟨a,_,_,e,hid⟩ := m.finite_model
  rw [← e]
  exact a.lower ha long hw hr range ((hid α).mpr h)

theorem private_obstruction (hp : m.rule.Private) (hide : m.hidden α)
    (advantage : m.bayes < 1/2) : α * L < 2 * (r : ℝ) + 1 := by
  obtain ⟨n,q,hq⟩ := m.rule.represent_private hp
  apply q.necessary_range m.initial m.nonneg m.total
  · rw [hq]
    exact m.stationary
  · unfold PrivateRule.joint
    rw [hq]
    exact hide.fixedReads
  · unfold PrivateRule.joint
    rw [hq]
    exact advantage

theorem chance_limit (ha : 0 < α) (ht : θ < 1) (w L r : ℕ → ℕ)
    (a : ∀ n, GeneralMovie (w n) (L n) (r n)) (long : Tendsto L atTop atTop)
    (conditions : ∀ᶠ n in atTop, 1 ≤ w n ∧ 1 ≤ r n ∧ (a n).hidden α ∧
      2 * (r n : ℝ) * w n * log 99 ≤ θ * log (L n)) :
    Tendsto (fun n => (a n).bayes) atTop (nhds (1/2)) := by
  choose b _ _ err hide using fun n => (a n).finite_model
  simp_rw [← err]
  apply thin_chance ha ht w L r b long
  filter_upwards [conditions] with n hn
  exact ⟨hn.1,hn.2.1,(hide n α).mpr hn.2.2.1,hn.2.2.2⟩

end GeneralMovie
end ArrowTime
