module
public import ArrowTime.ChainGrid
@[expose] public section

/-! Uniform constructions for the full regime 1 ≤ w ≤ r ≤ L.
Take tiles of length ⌊r/4⌋ and one pair per link. -/

noncomputable section
open Real
namespace ArrowTime
variable {w L q n r k : ℕ} {α : ℝ}

theorem chain_movie (hw : 0 < w) (hn : 0 < n) (hq : 0 < q) (fit : 2*n*q ≤ L)
    (width : w ≤ r) (reach : 4*n ≤ r) (big : 16 < w*n) (small : 16*k < w*n*q) :
    ∃ a : Movie w L r, a.uniform ∧ Blind a.initial a.rule.transition k ∧
      a.bayes ≤ q * exp (-(tileRate * (w*n))) := by
  have close : (Chain.grid w fit).Reach r := by
    rintro c ⟨b,i⟩
    exact Chain.adjacent fit width reach b b le_rfl (Nat.le_succ _) c (!c) i i
  have M : Fintype.card (Fin w × Fin n) = w*n := by simp
  have cost : 16*k < Fintype.card (Fin w × Fin n) * q := by rwa [M]
  have size : 16 < Fintype.card (Fin w × Fin n) := by rwa [M]
  simpa only [M,Nat.cast_mul] using
    Code.build _ Chain.test _ _ close (Chain.local_grid hw hn fit width reach)
      size (Chain.shield _ cost) (Chain.robust _ hq)

theorem floor_half {m t : ℕ} (ht : 0 < t) (fit : t ≤ m) : m ≤ 2 * (t * (m/t)) := by
  have eq := Nat.mod_add_div m t
  have lt := Nat.mod_lt m ht
  have := Nat.le_mul_of_pos_right t (Nat.div_pos fit ht)
  omega

theorem narrow_movie (ha : 0 < α) (small : α ≤ 1/128) (hw : 1 ≤ w)
    (width : w ≤ r) (hr : 68 ≤ r) (range : r ≤ L) :
    ∃ a : Movie w L r, a.uniform ∧ a.hidden α ∧
      a.bayes ≤ L * exp (-(tileRate / 8 * r * w)) := by
  let n := r / 4
  let q := L / (2*n)
  have hn : 17 ≤ n := by unfold n; omega
  have reach : 4*n ≤ r := by unfold n; omega
  have cost : r ≤ 8*n := by unfold n; omega
  have fit : 2*n*q ≤ L := Nat.mul_div_le _ _
  have cover : L ≤ 4*n*q := by
    rw [show 4*n*q = 2*(2*n*q) by ring]
    exact floor_half (by omega) (by omega)
  have hq : 0 < q := Nat.div_pos (by omega) (by omega)
  have big : 16 < w*n := hn.trans (Nat.le_mul_of_pos_left n hw)
  have small' : 16 * ⌊α*w*L⌋₊ < w*n*q := by
    have b : (⌊α*w*L⌋₊ : ℝ) ≤ 1/128 * w * L :=
      (Nat.floor_le (by positivity)).trans (by gcongr)
    have count : 128 * ⌊α*w*L⌋₊ ≤ w * L := by
      exact_mod_cast (show (128:ℝ) * ⌊α*w*L⌋₊ ≤ w * L by linarith)
    have bound : w * L ≤ 4 * (w*n*q) :=
      (Nat.mul_le_mul_left w cover).trans_eq (by ring)
    have pos : 0 < w*n*q := by positivity
    omega
  obtain ⟨a,u,h,b⟩ := chain_movie hw (by omega) hq fit width reach big small'
  refine ⟨a,u,h,b.trans ?_⟩
  have ql : q ≤ L := Nat.div_le_self _ _
  apply mul_le_mul (by exact_mod_cast ql) _ (exp_pos _).le (by positivity)
  rw [exp_le_exp]
  have b' : (r : ℝ) ≤ 8*n := by exact_mod_cast cost
  linarith [mul_le_mul_of_nonneg_left b' (show 0 ≤ tileRate * w from
    mul_nonneg tileRate_pos.le (by positivity))]

theorem narrow_exponential (ha : 0 < α) (small : α ≤ 1/128) (hw : 1 ≤ w)
    (width : w ≤ r) (hr : 68 ≤ r) (range : r ≤ L)
    (scale : 16 / tileRate * log L ≤ r * w) :
    ∃ a : Movie w L r, a.uniform ∧ a.hidden α ∧
      a.bayes ≤ exp (-(tileRate / 16 * r * w)) := by
  obtain ⟨a,u,h,b⟩ := narrow_movie ha small hw width hr range
  refine ⟨a,u,h,b.trans ?_⟩
  have pos : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  rw [← exp_log pos,← exp_add,exp_le_exp]
  rw [div_mul_eq_mul_div,(div_le_iff₀ tileRate_pos)] at scale
  linarith

end ArrowTime
