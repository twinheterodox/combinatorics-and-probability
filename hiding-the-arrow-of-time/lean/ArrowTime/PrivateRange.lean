module
public import ArrowTime.ResponseError
@[expose] public section

/-! Proposition 10. Any positive viewing fraction up to 1/64 works.
The constants in the construction do not depend on the shape. -/

noncomputable section
open Finset Real
namespace ArrowTime

structure PrivateMovie (w L r : ℕ) where
  S : Site w L → Type
  [finite : ∀ i, Fintype (S i)]
  rule : PrivateRule S r
  initial : Frame w L → ℝ
  stationary : rule.shared.Stationary initial

attribute [instance] PrivateMovie.finite

variable {w L r : ℕ} {α : ℝ}
namespace PrivateMovie
variable (m : PrivateMovie w L r)

def bayes := error (m.rule.joint m.initial)
def hidden (α : ℝ) := Blind m.initial m.rule.transition ⌊α*w*L⌋₊

theorem necessary (hide : m.hidden α) (advantage : m.bayes < 1/2) :
    α * L < 2 * (r : ℝ) + 1 :=
  m.rule.necessary_range m.initial m.stationary.nonneg m.stationary.total
    m.stationary.stationary hide.fixedReads advantage

end PrivateMovie

theorem private_construction (ha : 0 < α) (small : α ≤ 1/64)
    (shape : w ≤ L) (big : 34 ≤ w * L) :
    ∃ m : PrivateMovie w L L, m.initial = (fun _ => uniformMass (Frame w L)) ∧
      m.hidden α ∧ m.bayes ≤ exp (-((w:ℝ) * L) / 128) := by
  let M := w * L / 2
  let d := M / 2
  let c := w * L - d
  have hM : 16 < M := by unfold M; omega
  have hc : M ≤ c := by unfold c d M; omega
  have hd : d + c = w * L := by unfold c d M; omega
  have count : w * L ≤ 8 * d := by unfold d M; omega
  have budget : 16 * ⌊α * w * L⌋₊ ≤ M := by
    have b : (⌊α * w * L⌋₊ : ℝ) ≤ 1/64 * w * L :=
      (Nat.floor_le (by positivity)).trans (by gcongr)
    have c₁ : 64 * ⌊α * w * L⌋₊ ≤ w * L := by
      exact_mod_cast (show (64:ℝ) * ⌊α * w * L⌋₊ ≤ w * L by linarith)
    unfold M
    omega
  obtain ⟨A,good⟩ := Code.good_matrix (I := Fin M) (J := Fin d)
    (by simp [d]) (by simpa using hM)
  obtain ⟨src⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin M) (β := Fin c) (by simpa using hc)
  let a : Response w L (Fin M) (Fin d) (Fin c) :=
    ⟨Fintype.equivOfCardEq (by simp [Site,hd]),src,A,good⟩
  let m : PrivateMovie w L L :=
    { S := fun _ => Bool
      rule := a.rule shape
      initial := fun _ => uniformMass (Frame w L)
      stationary := a.stationary shape }
  refine ⟨m,rfl,a.blind shape (by simpa using budget), (a.exponential shape).trans ?_⟩
  rw [Fintype.card_fin,exp_le_exp]
  have h : (w:ℝ) * L ≤ 8 * d := by exact_mod_cast count
  linarith

def privateRanges (w L : ℕ) (α : ℝ) : Set ℕ :=
  {r | 1 ≤ r ∧ r ≤ L ∧ ∃ m : PrivateMovie w L r, m.hidden α ∧ m.bayes ≤ 1 / (↑(4 : ℕ) : ℝ)}

theorem private_threshold (ha : 0 < α) (small : α ≤ 1/64) :
    ∃ N : ℕ, ∀ (w L : ℕ), N ≤ L → 1 ≤ w → w ≤ L →
      ∃ r, IsLeast (privateRanges w L α) r ∧ α / 4 * L ≤ r ∧ r ≤ L := by
  refine ⟨max 384 ⌈2/α⌉₊,?_⟩
  intro w L long hw shape
  obtain ⟨hl,hα⟩ := max_le_iff.mp long
  have size : 384 ≤ w * L := hl.trans (Nat.le_mul_of_pos_left L hw)
  obtain ⟨m,_,hide,bound⟩ := private_construction ha small shape (by omega)
  have low : m.bayes ≤ 1/4 := by
    apply bound.trans
    rw [neg_div,exp_neg,inv_eq_one_div]
    have b : (384:ℝ) ≤ w * L := by exact_mod_cast size
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp ((w:ℝ)*L/128)])
  have nonempty : (privateRanges w L α).Nonempty :=
    ⟨L,hw.trans shape,le_rfl,m,hide,low⟩
  classical
  let r := Nat.find nonempty
  have hr : r ∈ privateRanges w L α := Nat.find_spec nonempty
  have least : ∀ ⦃u⦄, u ∈ privateRanges w L α → r ≤ u :=
    fun _ hu => Nat.find_min' nonempty hu
  refine ⟨r,⟨hr,least⟩,?_,hr.2.1⟩
  obtain ⟨a,hidden,quarter⟩ := hr.2.2
  have enough := (div_le_iff₀ ha).mp (Nat.ceil_le.mp hα)
  have b := a.necessary hidden (quarter.trans_lt (by norm_num))
  linarith

end ArrowTime
