module

public import LightLabel.Values

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

def limit := (↑D.d-1:ℤ)*D.t+D.r

theorem flip_P {j : ℕ} (hd : j < D.d) (i : ℤ) : D.flip.P j i = D.P j (D.n-i) := by
  have hq (k : ℕ) : D.flip.q k = D.q k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [q,q,ih];rfl
  have he := (D.flip.eval_coords i).trans (D.eval_coords (D.n-i)).symm
  simp only [read,hq] at he
  exact D.unique he _ hd

theorem at_limit : D.P (D.d-1) D.limit = -((D.d:ℤ)-1) := by
  have := D.deg_five
  have he := (D.level_gap (j:=D.d-1) (by omega) (by omega)).eq
  rw [Nat.cast_sub (by omega),Nat.cast_one] at he
  exact he

theorem before_limit {i : ℤ} (hi : i < D.limit) : 0 ≤ D.P (D.d-1) i := by
  have := D.deg_five
  have ht := D.before
  let v := i-↑(D.d-1)*D.t
  have hv : v < D.r := by
    unfold v
    unfold limit at hi
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    omega
  have hd : D.d-1 < D.d := Nat.sub_lt (by omega) (by decide)
  have he := D.at_offset hd v
  rw [show ↑(D.d-1)*D.t+v=i by unfold v;omega,D.R_small hd _ hv] at he
  have := D.early_digit (i:=v) (by omega)
  omega

theorem limit_span : D.limit+D.flip.limit ≤ D.n := by
  have hd := D.deg_five
  by_contra! h
  have he := D.flip.before_limit (i:=D.n-D.limit) (by omega)
  change 0 ≤ D.flip.P (D.d-1) _ at he
  rw [D.flip_P (by omega),sub_sub_cancel,D.at_limit] at he
  omega

theorem length_bound : ((D.d:ℤ)-1)*D.m+2*D.r ≤ D.n := by
  have h := D.limit_span
  unfold limit at h
  rw [D.flip_gap] at h
  change _ + (((D.d:ℤ)-1)*(D.m-D.t)+D.r) ≤ D.n at h
  linarith

theorem diff_pos {j k : ℕ} (h : j < k) :
    (j:ℤ)*D.t+D.t ≤ (k:ℤ)*D.t := by
  have := mul_le_mul_of_nonneg_right (show (j:ℤ)+1 ≤ k by omega) D.tpos.le
  linarith

theorem different_rows {v w : ℤ} (hv : v < w) (hw : w-v < 2*D.t)
    (hg : w-v ≠ D.t) (j k : ℕ) : (j:ℤ)*D.t+v ≠ (k:ℤ)*D.t+w := by
  intro he
  have ht := D.tpos
  by_cases h : j ≤ k
  · have := mul_le_mul_of_nonneg_right (show (j:ℤ) ≤ k by omega) ht.le
    omega
  by_cases hn : j = k+1
  · rw [hn,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at he
    omega
  have hle := mul_le_mul_of_nonneg_right (show (k:ℤ)+2 ≤ j by omega) ht.le
  linarith

end Table
end LightLabel
