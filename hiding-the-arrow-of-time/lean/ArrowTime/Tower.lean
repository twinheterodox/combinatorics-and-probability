module
public import ArrowTime.Quality
public import ArrowTime.ChargeRate
@[expose] public section

/-! Build every height with its designated side, privacy budget and error. -/
noncomputable section
namespace ArrowTime.Ladder
open Layout

variable {H j h s m u : ℕ} {σ v : ℝ}

theorem Quality.bill (g : Quality H j h s m) (le : h ≤ H) (low : Low σ v) :
    cost s (thick H j h) σ ≤ v^thick H j h/2 := by
  apply local_cost low (by unfold thick; positivity)
  have a := (g.finish le).1.trans (Nat.mul_le_mul_left multiplier (square H j h))
  exact (Nat.le_add_right s _).trans a

theorem cap (H j h : ℕ) :
    splitN H j h * splitN H j h ≤ 2^66 * thick H j (h+1) := by
  have e := (branch H j h).2
  rw [← sq]
  refine (Nat.pow_le_pow_left e 2).trans ?_
  rw [mul_pow,← pow_mul]
  exact Nat.mul_le_mul_left _ (twice H j (h+1))

theorem child_cost (low : Low σ v) (H j h : ℕ) :
    let n := splitN H j h
    (2:ℝ)^(n*n)*(v^thick H j h)^(2048*n) ≤ v^thick H j (h+1)/2 := by
  apply le_trans _ (price_count low (by unfold thick; positivity) (cap H j h))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← pow_mul,Nat.mul_comm]
  exact pow_le_pow_of_le_one low.pos low.one (ratio H j h)

theorem build (low : Low σ v) (H j h : ℕ) (le : h ≤ H) (u : ℕ)
    (startWidth : thick H j h ≤ u) (hu : u ≤ 2^44*weight H h*thick H j h) :
    ∃ s m, Quality H j h s m ∧ Block (bits H h) h u m s σ (v ^ thick H j h) := by
  have hv := low.pos
  induction h generalizing u with
  | zero =>
    have g := initial hu
    have pos := (start H j).2
    refine ⟨_,_,g,foundation (by omega) low.noise ?_⟩
    have c := g.bill le low
    rw [pos] at c ⊢
    exact c.trans (half_le_self (by positivity))
  | succ h ih =>
    obtain ⟨s,m,g,child⟩ := ih (by omega) _ (increasing H j h) (upper H j h)
    have next := g.step hu
    refine ⟨_,_,next,grow (by unfold thick; positivity) startWidth
      (by unfold bits; omega) (ports H h) (enough H j h) low.noise
      (by positivity) ?_ child⟩
    exact (add_le_add (next.bill le low) (child_cost low H j h)).trans (by rw [add_halves])

theorem root (low : Low σ v) (H j : ℕ) :
    let S := scale H j H
    ∃ s m, extent s S ≤ multiplier*S ∧ S^2 ≤ 2*m ∧
      Block (bits H H) H S m s σ (v^S) ∧ cost (extent s S) S σ + v^S ≤ 2*v^S := by
  have hw : 1 ≤ 2^44 * weight H H := by unfold weight; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨s,m,g,b⟩ := build low H j H le_rfl _ le_rfl (Nat.le_mul_of_pos_left _ hw)
  obtain ⟨len,budget⟩ := g.finish le_rfl
  rw [end_eq] at b len
  refine ⟨_,_,len,budget,b,?_⟩
  have hv := low.pos
  have c := local_cost low (by unfold scale; positivity : 0 < scale H j H)
    (len.trans (Nat.mul_le_mul_left multiplier (Nat.le_self_pow (by decide) _)))
  linarith only [c,show 0 ≤ v^scale H j H by positivity]

end ArrowTime.Ladder
