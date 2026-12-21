module

public import DiceCrossing.LetacValues.Recurrence
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

@[expose] public section
noncomputable section
namespace Letac.Columns
open Finset Polynomial
variable {a u v : ℝ} {t r : ℤ} {D : Finset ℤ} {b : ℤ → ℝ}
  {i j : ℕ} {c d : ℤ}

theorem Column.unique (ha : IsIntegral ℤ a) (hj : j < (minpoly ℚ a).natDegree)
    (h : Column a j c u) (h' : Column a j d u) : c = d := by
  obtain ⟨p,hp,h₁,rfl⟩ := h
  obtain ⟨q,hq,h₂,rfl⟩ := h'
  have hv : aeval a (p-q) = 0 := by rw [map_sub,hp,hq,sub_self]
  have hm := minpoly.isIntegrallyClosed_dvd ha hv
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha,
      (minpoly.monic ha).natDegree_map] at hj
  by_contra he
  have hn : p-q ≠ 0 := sub_ne_zero.mpr (fun e ↦ he (e ▸ rfl))
  have hd : (p-q).natDegree ≤ j := natDegree_le_iff_coeff_eq_zero.mpr
    (fun k hk ↦ by simp [h₁ k hk,h₂ k hk])
  exact hj.not_ge ((natDegree_le_of_dvd hm hn).trans hd)

theorem Column.raise_degree (h : Column a i c u) (he : i < j) : Column a j 0 u := by
  obtain ⟨p,rfl,hp,_⟩ := h
  exact ⟨p,rfl,fun k hk ↦ hp _ (he.trans hk),hp _ he⟩

def mark (j : ℕ) (side : Bool) : ℤ :=
  if side then -(j:ℤ)*(-1)^j else (-1)^j

theorem mark_ne (hj : 0 < j) (side : Bool) : mark j side ≠ 0 := by
  have hn : j ≠ 0 := by omega
  cases side <;> simp [mark,hn]

theorem mark_inj {v w : Bool} (h : mark j v = mark j w) : v=w := by
  have he : -(j:ℤ)*(-1)^j ≠ (-1)^j := by
    intro h
    have hz : -(j:ℤ) = 1 := mul_right_cancel₀ (pow_ne_zero j (by decide : (-1:ℤ) ≠ 0))
      (h.trans (one_mul _).symm)
    omega
  cases v <;> cases w
  · rfl
  · exact (he h.symm).elim
  · exact (he h).elim
  · rfl

theorem distinguish (ha : IsIntegral ℤ a) (hi : 0 < i) (hj : 0 < j)
    (di : i < (minpoly ℚ a).natDegree) (dj : j < (minpoly ℚ a).natDegree)
    {s v : Bool} (p : Column a i (mark i s) u) (q : Column a j (mark j v) u) :
    i=j ∧ s=v := by
  rcases lt_trichotomy i j with h|h|h
  · exact (mark_ne hj v (Column.unique ha dj q (p.raise_degree h))).elim
  · subst j
    exact ⟨rfl,mark_inj (Column.unique ha di p q)⟩
  · exact (mark_ne hi s (Column.unique ha di p (q.raise_degree h))).elim

theorem avoids (ha : IsIntegral ℤ a) (hi : 0 < i) (di : i < (minpoly ℚ a).natDegree)
    {s : Bool} (p : Column a i (mark i s) u) (m : ℤ) : u ≠ m := by
  rintro rfl
  exact mark_ne hi s (Column.unique ha di p ((Column.int m).raise_degree hi))

theorem Recurrence.count (h : Recurrence a t r D b) (ha : IsIntegral ℤ a)
    {W : Finset ℝ} (mem : ∀ z, b z ≠ 0 → b z ≠ 1 → b z ∈ W) :
    2 * (minpoly ℚ a).natDegree - 2 ≤ W.card := by
  let J := (range (minpoly ℚ a).natDegree).erase 0
  let S : Finset (ℕ × Bool) := J ×ˢ univ
  let loc (p : ℕ × Bool) : ℤ := p.1*t + if p.2 then r else 0
  have col (p : ℕ × Bool) : Column a p.1 (mark p.1 p.2) (b (loc p)) := by
    rcases p with ⟨j,_|_⟩
    · simpa [mark,loc] using h.at_multiple j
    · simpa [mark,loc] using h.at_offset j
  have valid {p} (hp : p ∈ S) : 0 < p.1 ∧ p.1 < (minpoly ℚ a).natDegree := by
    obtain ⟨hn,hl⟩ := mem_erase.mp (mem_product.mp hp).1
    exact ⟨Nat.pos_of_ne_zero hn,mem_range.mp hl⟩
  have bound : S.card ≤ W.card := by
    apply card_le_card_of_injOn (fun p ↦ b (loc p))
    · intro p hp
      have hn := avoids ha (valid hp).1 (valid hp).2 (col p)
      exact mem _ (by simpa using hn 0) (by simpa using hn 1)
    · intro p hp q hq he
      change b (loc p) = b (loc q) at he
      have cp := col p
      rw [he] at cp
      exact Prod.ext_iff.mpr
        (distinguish ha (valid hp).1 (valid hq).1 (valid hp).2 (valid hq).2 cp (col q))
  have hc : S.card = J.card * 2 := by simp [S]
  have hj : (minpoly ℚ a).natDegree ≤ J.card+1 := by
    have hs : range (minpoly ℚ a).natDegree ⊆ insert 0 J := by
      intro k hk
      by_cases he : k = 0
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert_of_mem (mem_erase.mpr ⟨he,hk⟩)
    have := card_le_card hs
    rw [card_range] at this
    exact this.trans (card_insert_le ..)
  omega

end Letac.Columns
