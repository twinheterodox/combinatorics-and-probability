module
public import ArrowTime.Quality
public import ArrowTime.Narrow
@[expose] public section

/-! Fit a whole row of roots with constant losses in each dimension. -/
noncomputable section
namespace ArrowTime.Ladder

def pitch := multiplier * 64
def divisor := 4 * pitch
def span := 2^33 * pitch
def areaFactor := span * (2*pitch) * 2
def bandFactor := 2 * divisor * span

theorem pitch_pos : 0 < pitch := by decide
theorem divisor_big : 192 ≤ divisor := by decide
theorem divisor_pos : 0 < divisor := by decide
theorem area_pos : 0 < areaFactor := by decide
theorem band_pos : 0 < bandFactor := by decide

structure Packing (w L r t S q : ℕ) : Prop where
  tile : 3*(64*t) ≤ r
  row : 0 < q
  few : q ≤ L
  fit : multiplier*S*t ≤ w
  along : q*(multiplier*S)*(64*t) ≤ L
  band : r*w ≤ bandFactor*(t*t*S)
  area : ∀ m : ℕ, S^2 ≤ 2*m → w*L ≤ areaFactor*(t*t*(q*m))

theorem pack {w L r T : ℕ} (large : 5 ≤ T) (hr : divisor*T ≤ r)
    (wide : r ≤ w) (shape : w ≤ L) :
    ∃ t H j q, T ≤ t ∧ Packing w L r t (scale H j H) q := by
  let t := r / divisor
  have ht : T ≤ t := (Nat.le_div_iff_mul_le divisor_pos).mpr (by rwa [mul_comm])
  have pos : 0 < t := by omega
  have d := divisor_pos
  have p := pitch_pos
  have fit : divisor*t ≤ r := Nat.mul_div_le _ _
  have length : r ≤ 2*(divisor*t) :=
    floor_half d ((Nat.le_mul_of_pos_right divisor (by omega : 0 < T)).trans hr)
  have inside : pitch*t ≤ w := by
    exact (Nat.mul_le_mul_right t (by unfold divisor; omega : pitch ≤ divisor)).trans
      (fit.trans wide)
  obtain ⟨H,j,h₁,h₂⟩ := choose_scale (Nat.div_pos inside (by positivity))
  let S := scale H j H
  have hS : 0 < S := by unfold S scale; positivity
  have a : pitch*t*S ≤ w := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by positivity)).mp h₁
  have b : w ≤ span*t*S := by
    apply (floor_half (by positivity) inside).trans
    calc
      _ ≤ 2*(pitch*t*(2^32*S)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ h₂.le)
      _ = _ := by unfold span; ring
  let q := L / (pitch*t*S)
  have c : pitch*t*S*q ≤ L := Nat.mul_div_le _ _
  have e : L ≤ 2*(pitch*t*S*q) := floor_half (by positivity) (a.trans shape)
  refine ⟨t,H,j,q,ht,?_,Nat.div_pos (a.trans shape) (by positivity),Nat.div_le_self _ _,?_,?_,?_,?_⟩
  · rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ divisor_big).trans fit
  · change multiplier*S*t ≤ w
    calc
      _ ≤ 64*(multiplier*S*t) := by omega
      _ = pitch*t*S := by unfold pitch; ring
      _ ≤ _ := a
  · exact le_trans (le_of_eq (show q*(multiplier*S)*(64*t) = pitch*t*S*q by unfold pitch; ring)) c
  · exact (Nat.mul_le_mul length b).trans_eq (by unfold bandFactor S; ring)
  · intro m hm
    calc
      w*L ≤ span*t*S*(2*(pitch*t*S*q)) := Nat.mul_le_mul b e
      _ = span*(2*pitch)*(t*t*q)*S^2 := by ring
      _ ≤ span*(2*pitch)*(t*t*q)*(2*m) := Nat.mul_le_mul_left _ hm
      _ = _ := by unfold areaFactor; ring

end ArrowTime.Ladder
