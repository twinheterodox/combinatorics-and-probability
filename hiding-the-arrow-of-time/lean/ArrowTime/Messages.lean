module
public import ArrowTime.Contraction
@[expose] public section

/-! Predict one further output after a run of observed blocks. Conditioning
on more blocks to the left cannot leave the interval shared by all current
seed states. The estimate holds for nonconstant kernels along the strip. -/

noncomputable section
open Finset
open Real (log)
namespace ArrowTime.Strip

structure Chain (X : Type) [Fintype X] (a : ℝ) where
  ν : X → ℝ
  nonneg : ∀ i, 0 ≤ ν i
  total : ∑ i, ν i = 1
  K : ℕ → X → X → ℝ
  pos : 0 < a
  le : a ≤ 1
  lower : ∀ j x i, a ≤ K j x i
  upper : ∀ j x i, K j x i ≤ 1

theorem log_diff_le {x y a d : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y)
    (hd : 0 ≤ d) (h : x - y ≤ d) : log x - log y ≤ a⁻¹ * d := by
  have py := ha.trans_le hy
  have px := ha.trans_le hx
  rw [← Real.log_div px.ne' py.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos px py)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ py]
  have e : a⁻¹ * d * a = d := by field_simp
  linarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ a⁻¹ * d by positivity)]

namespace Chain
variable {X : Type} [Fintype X] {a : ℝ} (q : Chain X a)

def msg (i : ℕ) : ℕ → X → ℝ
  | 0 => fun _ => 1
  | s+1 => step q.ν (q.K i) (msg (i+1) s)

def mass (i s : ℕ) : ℝ := mean q.ν (q.msg i s)

def pred (i s : ℕ) : ℝ := q.mass i (s+1) / q.mass i s

theorem msg_pos (i s : ℕ) (x : X) : 0 < q.msg i s x := by
  induction s generalizing i x with
  | zero => simp [msg]
  | succ s ih =>
    exact step_pos q.nonneg q.total (ih (i+1)) (fun z y => q.pos.trans_le (q.lower i z y)) x

theorem mass_pos (i s : ℕ) : 0 < q.mass i s :=
  mean_pos q.nonneg q.total (q.msg_pos i s)

theorem mass_zero (i : ℕ) : q.mass i 0 = 1 := by
  simp [mass, mean, msg, q.total]

theorem start (i : ℕ) : Bracket (q.msg i 0) (q.msg i 1) a 1 := by
  intro x
  have lower : a ≤ ∑ y, q.ν y * q.K i x y := by
    calc
      a = ∑ y, q.ν y * a := by rw [← sum_mul, q.total, one_mul]
      _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (q.lower i x y) (q.nonneg y)
  have upper : ∑ y, q.ν y * q.K i x y ≤ 1 := by
    apply le_trans _ q.total.le
    exact sum_le_sum fun y _ => mul_le_of_le_one_right (q.nonneg y) (q.upper i x y)
  simpa only [msg, step, mean, mul_one] using And.intro lower upper

theorem propagate (i s : ℕ) {b c : ℝ}
    (h : Bracket (q.msg i s) (q.msg i (s+1)) b c) (n : ℕ) (hn : n ≤ i) :
    Bracket (q.msg (i-n) (n+s)) (q.msg (i-n) (n+s+1)) b c := by
  induction n with
  | zero => simpa only [Nat.sub_zero, Nat.zero_add] using h
  | succ n ih =>
    have e : i - (n+1) + 1 = i - n := by omega
    rw [Nat.succ_add]
    change Bracket (step q.ν (q.K (i-(n+1))) (q.msg (i-(n+1)+1) (n+s)))
      (step q.ν (q.K (i-(n+1))) (q.msg (i-(n+1)+1) (n+s+1))) b c
    rw [e]
    exact (ih (by omega)).step q.nonneg
      (fun x y => q.pos.le.trans (q.lower _ x y))

theorem pred_lower (i s : ℕ) : a ≤ q.pred i s := by
  have h := q.propagate (i+s) 0 (q.start (i+s)) s (by omega)
  rw [Nat.add_sub_cancel, Nat.add_zero] at h
  exact (h.ratio q.nonneg (q.mass_pos i s)).1

theorem narrow (i s : ℕ) :
    ∃ b c, Bracket (q.msg i s) (q.msg i (s+1)) b c ∧ c - b ≤ (1-a)^s := by
  induction s generalizing i with
  | zero => exact ⟨a,1,q.start i,by rw [pow_zero]; linarith [q.pos]⟩
  | succ s ih =>
    obtain ⟨b,c,h,hd⟩ := ih (i+1)
    obtain ⟨b',c',h',width⟩ := h.contract q.nonneg q.total (q.msg_pos (i+1) s)
      q.pos.le (q.lower i) (q.upper i)
    refine ⟨b',c',h',?_⟩
    rw [width, pow_succ']
    exact mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr q.le)

theorem forget (i s : ℕ) : |log (q.pred 0 (i+s)) - log (q.pred i s)| ≤
    a⁻¹ * (1-a)^s := by
  obtain ⟨b,c,h,width⟩ := q.narrow i s
  have h' := q.propagate i s h i le_rfl
  rw [Nat.sub_self] at h'
  have short : b ≤ q.pred i s ∧ q.pred i s ≤ c := h.ratio q.nonneg (q.mass_pos i s)
  have full : b ≤ q.pred 0 (i+s) ∧ q.pred 0 (i+s) ≤ c :=
    h'.ratio q.nonneg (q.mass_pos 0 (i+s))
  have nn := pow_nonneg (sub_nonneg.mpr q.le) s
  rw [abs_sub_le_iff]
  exact ⟨log_diff_le q.pos (q.pred_lower _ _) (q.pred_lower _ _) nn (by linarith),
    log_diff_le q.pos (q.pred_lower _ _) (q.pred_lower _ _) nn (by linarith)⟩

theorem truncated (i s : ℕ) :
    |log (q.pred 0 i) - log (q.pred (i-s) (min i s))| ≤ a⁻¹ * (1-a)^s := by
  rcases le_total i s with h|h
  · rw [Nat.sub_eq_zero_of_le h, min_eq_left h, sub_self, abs_zero]
    exact mul_nonneg (inv_nonneg.mpr q.pos.le) (pow_nonneg (sub_nonneg.mpr q.le) _)
  · simpa only [Nat.sub_add_cancel h, min_eq_right h] using q.forget (i-s) s

theorem telescope (m : ℕ) :
    ∑ i ∈ range m, log (q.pred 0 i) = log (q.mass 0 m) := by
  simp_rw [pred, Real.log_div (q.mass_pos _ _).ne' (q.mass_pos _ _).ne']
  rw [sum_range_sub (fun i => log (q.mass 0 i)), q.mass_zero, Real.log_one, sub_zero]

end Chain
end ArrowTime.Strip
