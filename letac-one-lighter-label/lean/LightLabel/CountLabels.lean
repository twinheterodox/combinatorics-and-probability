module

public import LightLabel.Remainder

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem power_floor {k : ℕ} {q : ℝ} (hk : k+1 ≤ D.d)
    (hq : q ≤ D.count) (hp : 0 ≤ q) : q^k*D.count ≤ D.count^D.d := by
  have hh := D.count_min
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hq k) D.count_pos.le).trans
    (by rw [← pow_succ];exact pow_le_pow_right₀ (by linarith) hk)

theorem mass_count (ht : D.t < D.s) (hu : D.d ≤ 51) : 301 ≤ D.lights.card := by
  have hd := D.deg_five
  have hq := D.count_min
  obtain ⟨hl,hs⟩ := Majorant.remainder D.d hd hu
  by_cases h : D.d ≤ 8
  · have he := D.N_lower ht hu (x:=4/5) (by norm_num) (by convert hs h using 1;norm_num)
    by_cases hh : D.d = 5
    · by_cases hf : D.U.card=4
      · exact D.small_case ht hh hf
      have hp : 5 ≤ D.count := by
        have := D.size
        unfold count
        exact_mod_cast (show 5 ≤ D.U.card by omega)
      exact D.enough (by linarith [D.power_floor (k:=4) hd hp (by norm_num)])
    exact D.enough (by linarith [D.power_floor (k:=5) (by omega) hq (by norm_num)])
  have he := D.N_lower ht hu (x:=1/100) (by norm_num) (by convert hl using 1;norm_num)
  exact D.enough (by linarith [D.power_floor (k:=8) (by omega) hq (by norm_num)])

theorem light_count : 301 ≤ D.lights.card := by
  by_cases h : 52 ≤ D.d
  · exact D.high h
  rcases lt_or_gt_of_ne D.offCenter with ht|ht
  · exact D.mass_count ht (by omega)
  · have he : D.flip.t < D.flip.s := by change D.m-D.t < D.m-(D.m-D.t);omega
    have hh : D.flip.d ≤ 51 := by change D.d ≤ 51;omega
    refine (D.flip.mass_count he hh).trans ?_
    refine card_le_card_of_injOn (fun i => D.n-i) (fun i hi => D.from_right hi) ?_
    intro a _ b _ ha
    dsimp at ha
    omega

theorem support_count : 303 ≤ D.S.card := D.total_count D.light_count
end Table
end LightLabel
