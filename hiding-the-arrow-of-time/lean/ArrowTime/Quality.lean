module
public import ArrowTime.Overhead
public import ArrowTime.Sizes
public import ArrowTime.Film
@[expose] public section

/-! Simultaneous bounds on the side length and the number of rows
needed to reveal any input. At least half the leaf budget survives. -/
noncomputable section
namespace ArrowTime.Ladder
open Layout

structure Quality (H j h s m : ℕ) : Prop where
  side : (s : ℝ) ≤ allowance * (total H h * scale H j h)
  hide : (scale H j h : ℝ)^2 ≤ m + total H h/16*(scale H j h : ℝ)^2

variable {H j h s m u : ℕ}

theorem initial (hu : u ≤ 2^44 * weight H 0 * thick H j 0) :
    Quality H j 0 (leafSize (bits H 0) u) 1 := by
  have w : weight H 0 = 1 := by simp [weight,depth]
  rw [w,(start H j).2] at hu
  constructor
  · rw [total_zero,(start H j).1,Nat.cast_one,one_mul,mul_one]
    have l : bits H 0 = 72 := by simp [bits,depth]
    exact_mod_cast (show leafSize (bits H 0) u ≤ allowance by
      rw [l]; unfold leafSize allowance; omega)
  · rw [total_zero,(start H j).1]
    norm_num

theorem add_side {s' n x S S' : ℕ} {d : ℝ} (hx : 1 ≤ x) (eq : S' = n*S)
    (le : (s:ℝ) ≤ allowance * (d*S)) (extraSide : s'*x ≤ n*s*x + allowance*S') :
    (s':ℝ) ≤ allowance * ((d+(x:ℝ)⁻¹)*S') := by
  have pos : (0:ℝ) < x := by exact_mod_cast hx
  have step : (s':ℝ)*x ≤ (n:ℝ)*s*x + (allowance:ℝ)*S' := by exact_mod_cast extraSide
  apply le_of_mul_le_mul_right _ pos
  apply step.trans
  calc
    _ ≤ (n:ℝ)*(allowance * (d*S))*x + (allowance:ℝ)*S' := by gcongr
    _ = _ := by rw [eq,Nat.cast_mul]; field_simp

theorem add_hide {x S n D : ℕ} {d : ℝ}
    (hx : 1 ≤ x) (hd : 0 ≤ d) (le : (S:ℝ)^2 ≤ m + d/16*(S:ℝ)^2)
    (loss' : 16*x*(n*n) ≤ 16*x*D+n*n) (cap : D ≤ n*n) :
    ((n:ℝ)*S)^2 ≤ D*(m:ℝ) + (d+(x:ℝ)⁻¹)/16*((n:ℝ)*S)^2 := by
  have pos : (0:ℝ) < x := by exact_mod_cast hx
  have a : (16:ℝ)*x*(n*n) ≤ 16*x*D+n*n := by exact_mod_cast loss'
  have gap : (n:ℝ)^2 ≤ D + (x:ℝ)⁻¹/16 * (n:ℝ)^2 := by
    field_simp
    nlinarith only [a]
  have b : (D:ℝ) ≤ (n:ℝ)^2 := by rw [sq]; exact_mod_cast cap
  have v := mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ D)
  have z := mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ d/16*(S:ℝ)^2)
  have u := mul_le_mul_of_nonneg_right gap (sq_nonneg (S:ℝ))
  linarith only [v,z,u]

theorem Quality.step (g : Quality H j h s m)
    (hu : u ≤ 2^44 * weight H (h+1) * thick H j (h+1)) :
    let n := splitN H j h
    Quality H j (h+1) (nextSize n (2048*n) (bits H h) s u) (nextBudget n (2048*n) m) := by
  have hx : 1 ≤ weight H (h+1) := Nat.one_le_pow _ _ (by decide)
  constructor
  · rw [total_succ]
    exact add_side hx (scale_next H j h) g.side (extra hu s)
  · rw [total_succ,scale_next,Nat.cast_mul,nextBudget,Nat.cast_mul]
    have a := loss hx (branch H j h).1
    have h0 : 0 ≤ total H h := Finset.sum_nonneg fun i _ => (share_pos _ i).le
    exact add_hide hx h0 g.hide a.2 a.1

theorem Quality.finish (g : Quality H j h s m) (le : h ≤ H) :
    extent s (thick H j h) ≤ multiplier * scale H j h ∧ (scale H j h)^2 ≤ 2*m := by
  have a := total_bound le
  have b : (s : ℝ) ≤ allowance * ((4:ℝ) * scale H j h) :=
    g.side.trans (by gcongr)
  have c : s ≤ allowance * (4 * scale H j h) := by exact_mod_cast b
  have d : thick H j h ≤ scale H j h := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have e : total H h/16 * (scale H j h : ℝ)^2 ≤ 4/16 * (scale H j h : ℝ)^2 := by gcongr
  constructor
  · unfold extent multiplier
    unfold allowance at c ⊢
    omega
  · have z : (scale H j h : ℝ)^2 ≤ 2*m := by linarith only [g.hide,e,sq_nonneg (scale H j h : ℝ)]
    exact_mod_cast z

end ArrowTime.Ladder
