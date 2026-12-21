module

public import LightLabel.Spacing

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem no_spaced (ht : D.t < D.s) : ¬ D.spaced := by
  intro ha
  obtain ⟨h,hb⟩ := D.departure ht
  let n : ℤ := ↑(h+1)*D.t
  have h₀ : D.bit (n-D.t) = 1 := by simpa [n] using D.totals hb D.zero
  have h₁ : D.bit (n+D.r-D.t) = 1 := D.totals hb D.r_mem
  have hh := hb.big
  have he : D.jump (h-1)*(D.J.coeff (D.r-↑(h+1)*D.delta)+↑h) =
      D.J.coeff (n+D.r)-1-D.Z (n-D.m)-D.J.coeff (n+D.r-D.s)+D.J.coeff (n-D.s) := by
    calc
      _ = D.E (n+D.r)-D.E n := by
        unfold n
        rw [(D.readings ht hb).1,(D.readings ht hb).2]
        ring
      _ = _ := by
        have hc := D.cancel_row ha D.Z n
        have hz : D.Z (n+D.r) = D.J.coeff (n+D.r)-1 := by
          rw [Z,D.ones hb.bound D.r_mem]
        rw [hz] at hc
        rw [E,E,h₀,h₁]
        omega
  have hz := D.J_binary (D.r-↑(h+1)*D.delta)
  have h₂ := D.J_binary (n+D.r)
  have h₃ := D.J_binary (n+D.r-D.s)
  have h₄ := D.J_binary (n-D.s)
  have h₅ := D.J_binary (n-D.m)
  have h₆ := D.bit_cases (n-D.m)
  have h₇ : -1 ≤ D.Z (n-D.m) ∧ D.Z (n-D.m) ≤ 1 := by unfold Z;omega
  have hp : 3 ≤ D.J.coeff (D.r-↑(h+1)*D.delta)+(h:ℤ) := by omega
  rcases lt_or_gt_of_ne hb.ne with hj|hj
  · have := mul_le_mul_of_nonneg_right (show D.jump (h-1) ≤ -1 by omega)
      (show 0 ≤ D.J.coeff (D.r-↑(h+1)*D.delta)+(h:ℤ) by omega)
    rw [he,neg_one_mul] at this
    have hk : h=3 := by omega
    have hn : n = 4*D.t := by simp [n,hk]
    have hle : D.Z (n-D.m) ≤ 0 := hn.symm ▸ D.no_change ht ha
    omega
  · have := le_mul_of_one_le_left (show 0 ≤ D.J.coeff (D.r-↑(h+1)*D.delta)+(h:ℤ) by omega)
      (show 1 ≤ D.jump (h-1) by omega)
    omega

theorem flip_units : D.flip.U = D.U := by
  ext i
  rw [D.flipped]
  exact ⟨fun hu ↦ by simpa using D.symmetry _ hu,D.symmetry _⟩

theorem flip_gap : D.flip.r = D.r := by
  apply le_antisymm
  · exact D.flip.r_le (by rw [D.flip_units];exact D.r_mem) D.r_pos.ne'
  · exact D.r_le (by rw [← D.flip_units];exact D.flip.r_mem) D.flip.r_pos.ne'

theorem irregular : ¬ D.spaced := by
  rcases lt_or_gt_of_ne D.offCenter with h|h
  · exact D.no_spaced h
  · have ht : D.flip.t < D.flip.s := by
      change D.m-D.t < D.m-(D.m-D.t)
      omega
    have := D.flip.no_spaced ht
    rwa [spaced,D.flip_units,D.flip_gap] at this

end Table
end LightLabel
