/- Adapted from Alessandro Baravelli, The Unfair 0–1 Polynomial Conjecture for Trinomial Factors.
   Apache-2.0. Imports relocated and code ported to Lean 4.36.0 by twinheterodox.
   https://github.com/esonde/unfair-polynomials-conjecture/blob/eb51634eb8a76db0957e257427493915fb85d206/lean/v3/Trinomial/Columns.lean -/
module

public import LightLabel.Trinomial.Support

@[expose] public section

/-! # The two-column contradiction (§3)

Only four entries of the difference are needed after its first nonzero
column. The second column enters through one linear combination.
-/

namespace Trinomial

/-- Coefficients after clearing the linear term in the reciprocal. -/
def adjust (c : ℤ → ℤ) (m r e n : ℤ) : ℤ := c n + e * (c (n-m) - c (n-r))

def difference (c j : ℤ → ℤ) (r s e n : ℤ) : ℤ :=
  adjust j (r+s) s e n - adjust c (r+s) r e n

namespace Columns

variable {c j : ℤ → ℤ} {r s e : ℤ} {k d : ℕ}

/-- The bottom entry of column h, bounded using the two progressions of ones. -/
private theorem lower (rows : Rows c r s d) (hj : ∀ n, j n ≤ 1) (e : ℤ)
    (h : ℕ) (hl : 2 ≤ h) (hu : h ≤ d) :
    difference c j r s e (h*r+s) ≤ e * (j (h*r-r) - j (h*r)) := by
  have h₀ : (h : ℤ)*r+s = ((↑(h-1 : ℕ) : ℤ)*r+(r+s)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  have h₁ : (h : ℤ)*r+s-(r+s) = (↑(h-1 : ℕ) : ℤ)*r := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  have h₂ : (h : ℤ)*r+s-r = (↑(h-2 : ℕ) : ℤ)*r+(r+s) := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]; ring
  have htop : c (h*r+s) = 1 := h₀.symm ▸ rows.bottom (h-1) (by omega)
  unfold difference adjust
  rw [htop, h₂, rows.bottom _ (by omega), h₁, rows.top _ (by omega),
    show (↑(h-1 : ℕ) : ℤ)*r = h*r-r by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring,
    add_sub_cancel_right]
  linarith [hj (h*r+s)]

/-- Propagate zeros leftwards in steps of s. At each step the extra digit
belongs to the preceding progression, or has negative index. -/
private theorem backwards (hr : 0 < r) (hs : r < s) (hk : 2 ≤ k)
    (pos : ∀ n, 0 ≤ j n) (neg : ∀ n < 0, j n = 0)
    (start : ∀ h : ℕ, 1 ≤ h → h < k → j (h*r) = 0)
    (step : ∀ n, n+s < k*r → j n ≤ j (n+s) + j (n-r)) :
    j (k*r-(r+s)) = 0 ∧ j (k*r+s-k*s) ≤ j (k*r-s) := by
  have stair (h : ℕ) (hu : h < k) (l : ℕ) (hl : 0 < h ∨ 0 < l) :
      j (h*r-l*s) = 0 := by
    induction h generalizing l with
    | zero =>
      have : 0 < l := by omega
      apply neg
      simp only [Nat.cast_zero, zero_mul, zero_sub]
      exact neg_neg_of_pos (mul_pos (by omega) (by omega))
    | succ h ih =>
      induction l with
      | zero => simpa using start (h+1) (by omega) hu
      | succ l il =>
        have a := il (Or.inl (by omega))
        have b := ih (by omega) (l+1) (Or.inr (by omega))
        let n : ℤ := (↑(h+1 : ℕ) : ℤ)*r - (↑(l+1 : ℕ) : ℤ)*s
        have en : n+s = (↑(h+1 : ℕ) : ℤ)*r - l*s := by unfold n; push_cast; ring
        have er : n-r = h*r - (↑(l+1 : ℕ) : ℤ)*s := by unfold n; push_cast; ring
        have hn : n+s < k*r := by
          rw [en]
          exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg (by omega) (by omega)))
            (mul_lt_mul_of_pos_right (by omega) hr)
        have hstep := step n hn
        rw [en, er, a, b] at hstep
        exact le_antisymm (by simpa [n] using hstep) (pos _)
  have prev (l : ℕ) (hl : 0 < l) : j (k*r-l*s-r) = 0 := by
    rw [show (k : ℤ)*r-l*s-r = (↑(k-1 : ℕ) : ℤ)*r-l*s by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring]
    exact stair _ (by omega) _ (Or.inr hl)
  have tail (l : ℕ) : j (k*r-(↑(l+1 : ℕ) : ℤ)*s) ≤ j (k*r-s) := by
    induction l with
    | zero => simp
    | succ l ih =>
      let n : ℤ := k*r - (↑(l+1+1 : ℕ) : ℤ)*s
      have en : n+s = k*r-(↑(l+1 : ℕ) : ℤ)*s := by unfold n; push_cast; ring
      have hn : n+s < k*r := by rw [en]; exact sub_lt_self _ (mul_pos (by omega) (by omega))
      have h := step n hn
      rw [en, show j (n-r) = 0 from prev (l+1+1) (by omega), add_zero] at h
      exact h.trans ih
  constructor
  · simpa [sub_add_eq_sub_sub_swap] using prev 1 (by decide)
  · rw [show (k : ℤ)*r+s-k*s = k*r-(↑(k-2+1 : ℕ) : ℤ)*s by
      rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_ofNat, Nat.cast_one]; ring]
    exact tail _

/-- The first column fixes the sign and rules out the borderline k = 2
when the trace is one. -/
private theorem sign (hr : 0 < r) (hs : r < s) (hk : 2 ≤ k) (hd : k < d)
    (rows : Rows c r s d) (hc : ∀ n, 0 ≤ c n) (hcneg : ∀ n < 0, c n = 0)
    (hj : ∀ n, j n = 0 ∨ j n = 1) (hjneg : ∀ n < 0, j n = 0)
    (he : e = 0 ∨ e = 1) (trace : j r = 1-e)
    (early : ∀ h : ℕ, 2 ≤ h → h < k → difference c j r s e (h*r+s) = 0)
    (before : ∀ n < k*r, 0 ≤ adjust j (r+s) s e n)
    {a : ℤ} (ha : a ≠ 0) (first : difference c j r s e (k*r) = -a)
    (second : difference c j r s e (k*r+s) = a * j (k*r+s-k*s)) :
    j (k*r) = 0 ∧ 1 ≤ a ∧ 1+e < k := by
  have jle (n : ℤ) : j n ≤ 1 := by rcases hj n with h|h <;> omega
  have jpos (n : ℤ) : 0 ≤ j n := by rcases hj n with h|h <;> omega
  unfold difference adjust at first
  rw [rows.top _ hd.le] at first
  rcases he with rfl | rfl
  · simp only [zero_mul, add_zero] at first
    rcases hj (k*r) with h|h <;> omega
  have starts (h : ℕ) (hl : 1 ≤ h) (hu : h < k) : j (h*r) = 0 := by
    induction h with
    | zero => omega
    | succ h ih =>
      by_cases hz : h = 0
      · subst h; simpa using trace
      have lb := lower rows jle 1 (h+1) (by omega) (by omega)
      rw [early _ (by omega) hu, show (↑(h+1 : ℕ) : ℤ)*r-r = h*r by push_cast; ring,
        ih (by omega) (by omega)] at lb
      have := jpos ((↑(h+1 : ℕ) : ℤ)*r)
      omega
  have step (n : ℤ) (hn : n+s < k*r) : j n ≤ j (n+s) + j (n-r) := by
    have h := before (n+s) hn
    unfold adjust at h
    rw [add_sub_cancel_right, show n+s-(r+s) = n-r by ring] at h
    omega
  obtain ⟨hz,hv⟩ := backwards hr hs hk jpos hjneg starts step
  have prev : j (k*r-r) = 0 := by
    rw [show (k : ℤ)*r-r = (↑(k-1 : ℕ) : ℤ)*r by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring]
    exact starts _ (by omega) (by omega)
  have cp : c (k*r-r) = 1 := by
    rw [show (k : ℤ)*r-r = (↑(k-1 : ℕ) : ℤ)*r by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring]
    exact rows.top _ (by omega)
  have lb := lower rows jle 1 k hk hd.le
  rw [second, prev] at lb
  have := hc (k*r-(r+s))
  have := jpos (k*r)
  have := jpos (k*r-s)
  rcases hj (k*r+s-k*s) with h | h <;> rw [h] at lb
  · refine ⟨by omega, by omega, ?_⟩
    by_contra hn
    have hk2 : k = 2 := by omega
    subst k
    norm_num at first h hz cp lb
    rw [show 2*r+s-2*s = 2*r-s by ring] at h
    rw [hcneg _ (by omega), h, hz, cp] at first
    have := jpos (2*r)
    omega
  · omega

/-- Eliminate the next coefficient by adding j_w times the upper entry
to the lower one. The resulting integer is simultaneously greater than
j_(w+s) and at most j_(w+s). -/
theorem exclude (hr : 0 < r) (hs : r < s) (hk : 2 ≤ k) (hd : k < d)
    (rows : Rows c r s d) (hc : ∀ n, 0 ≤ c n) (hcneg : ∀ n < 0, c n = 0)
    (hj : ∀ n, j n = 0 ∨ j n = 1) (hjneg : ∀ n < 0, j n = 0)
    (he : e = 0 ∨ e = 1) (trace : j r = 1-e)
    (early : ∀ h : ℕ, 2 ≤ h → h < k → difference c j r s e (h*r+s) = 0)
    (pre : ∀ n < k*r, difference c j r s e n = 0)
    {a : ℤ} (ha : a ≠ 0) (first : difference c j r s e (k*r) = -a)
    (second : difference c j r s e (k*r+s) = a * j (k*r+s-k*s))
    (last : let w := k*r+r-k*s
            difference c j r s e (k*r+(r+s)) + j w * difference c j r s e (k*r+r) =
              a * (k-1-e+j (w+s))) : False := by
  have before (n : ℤ) (hn : n < k*r) : 0 ≤ adjust j (r+s) s e n := by
    rw [show adjust j (r+s) s e n = adjust c (r+s) r e n from sub_eq_zero.mp (pre n hn)]
    unfold adjust
    rcases he with rfl | rfl
    · simpa using hc n
    · have := rows.step n
      omega
  obtain ⟨hu,ha',hke⟩ := sign hr hs hk hd rows hc hcneg hj hjneg he trace early before
    ha first second
  let w : ℤ := k*r+r-k*s
  have jl (n : ℤ) : j n ≤ 1 := by rcases hj n with h|h <;> omega
  have jp (n : ℤ) : 0 ≤ j n := by rcases hj n with h|h <;> omega
  have hks : r+s < k*s := by
    have := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ k by omega) (show 0 ≤ s by omega)
    omega
  have hur : (k : ℤ)*r < k*s := mul_lt_mul_of_pos_left hs (by omega)
  have hlo : e*j w ≤ j (w+s) := by
    have h := before (w+s) (by unfold w; omega)
    unfold adjust at h
    rw [add_sub_cancel_right, hjneg (w+s-(r+s)) (by unfold w; omega)] at h
    linarith
  have lb := lower rows jl e (k+1) (by omega) hd
  rw [Nat.cast_succ, add_mul, one_mul, add_sub_cancel_right, hu, add_assoc] at lb
  have htop : c (k*r+r) = 1 := by
    simpa [add_mul] using rows.top (k+1) hd
  have hupper : difference c j r s e (k*r+(r+s)) + j w * difference c j r s e (k*r+r)
      ≤ e*j w := by
    have := jp (k*r+r)
    have := jl (k*r+r)
    have := jl (k*r+r-(r+s))
    have := jp (k*r+r-s)
    have := hc (k*r+r-(r+s))
    have hct := rows.top k hd.le
    rcases hj w with hw|hw <;> rw [hw]
    · rcases he with rfl | rfl <;> omega
    · unfold difference adjust
      rw [htop, add_sub_cancel_right ((k : ℤ)*r) r, hct]
      unfold difference adjust at lb
      rcases he with rfl | rfl <;> omega
  have hv : j (w+s) < a * (k-1-e+j (w+s)) := by
    have h₀ : j (w+s) < k-1-e+j (w+s) := by omega
    exact h₀.trans_le (le_mul_of_one_le_left ((jp _).trans h₀.le) ha')
  exact (not_lt_of_ge (hupper.trans hlo)) (last.symm ▸ hv)

end Columns
end Trinomial
