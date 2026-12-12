module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
namespace TilingBoxes

/-- The cyclotomic multiplicity in the residue formula of Section 7. -/
def level (a b c d : ℕ) : ℕ :=
  let x := a%d
  let y := b%d
  let z := c%d
  let s := x+y+z
  min (min (min x y) (min z (d-x))) (min (min (d-y) (d-z)) (min (s-d) (2*d-s)))

/-- Degree budget for a lift of a relation at an odd lattice point. -/
def Fits (a b c d r x y z k : ℕ) : Prop :=
  x+y+z = 2*k+1 ∧ d*k+r+(a+b-d*x)+(a+c-d*y)+(b+c-d*z) ≤ a+b+c

variable {a b c d r x y z k : ℕ}

theorem strips (h : Fits a b c d r x y z k) :
    (d*k+r ≤ a+d*z ∧ a+d*z+r ≤ d*k+d) ∧
    (d*k+r ≤ b+d*y ∧ b+d*y+r ≤ d*k+d) ∧
    (d*k+r ≤ c+d*x ∧ c+d*x+r ≤ d*k+d) ∧
    d*k+r ≤ a+b+c ∧ a+b+c+r ≤ d*k+d := by
  obtain ⟨h₁,h₂⟩ := h
  have he : d*x+d*y+d*z = d*k+d*k+d := by
    rw [← mul_add,← mul_add,h₁];ring
  omega

private theorem position (hd : 0 < d) (hr : 0 < r) (h : d*k+r ≤ a+d*z ∧ a+d*z+r ≤ d*k+d) :
    d*(a/d)+d*z = d*k ∧ r ≤ a%d ∧ a%d+r ≤ d := by
  have ht := Nat.mod_add_div a d
  have hm := Nat.mod_lt a hd
  have he : a/d+z = k := by
    rcases lt_trichotomy (a/d+z) k with hl|he|hg
    · have := Nat.mul_le_mul_left d (show a/d+z+1 ≤ k by omega)
      rw [mul_add,mul_one,mul_add] at this;omega
    · exact he
    · have := Nat.mul_le_mul_left d (show k+1 ≤ a/d+z by omega)
      rw [mul_add,mul_one,mul_add] at this;omega
  have hm' : d*(a/d)+d*z = d*k := by rw [← mul_add,he]
  omega

theorem Fits.le_level (h : Fits a b c d r x y z k) (hd : 0 < d) (hr : 0 < r) :
    r ≤ level a b c d := by
  obtain ⟨ha,hb,hc,ht⟩ := strips h
  obtain ⟨a₁,a₂,a₃⟩ := position hd hr ha
  obtain ⟨b₁,b₂,b₃⟩ := position hd hr hb
  obtain ⟨c₁,c₂,c₃⟩ := position hd hr hc
  have he : d*x+d*y+d*z = d*k+d*k+d := by
    rw [← mul_add,← mul_add,h.1];ring
  have := Nat.mod_add_div a d
  have := Nat.mod_add_div b d
  have := Nat.mod_add_div c d
  unfold level
  simp only [le_min_iff]
  omega

theorem level_fits (h : r ≤ level a b c d) (hr : 0 < r) :
    ∃ x y z k, x ≤ k ∧ y ≤ k ∧ z ≤ k ∧ Fits a b c d r x y z k := by
  have := Nat.zero_le (a/d)
  have := Nat.zero_le (b/d)
  have := Nat.zero_le (c/d)
  refine ⟨a/d+b/d+1,a/d+c/d+1,b/d+c/d+1,a/d+b/d+c/d+1,by omega,by omega,by omega,by omega,?_⟩
  unfold level at h
  simp only [le_min_iff] at h
  simp only [mul_add,mul_one]
  have := Nat.mod_add_div a d
  have := Nat.mod_add_div b d
  have := Nat.mod_add_div c d
  omega

end TilingBoxes
