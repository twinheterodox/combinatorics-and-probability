module

public import LightLabel.Pairs

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem bonus_aux {i : ℤ} (h₂ : 2 ≤ D.P 2 i)
    (h₃ : D.P 3 i = 0 ∨ (D.P 3 i = 1 ∧ D.P 2 (3*D.t) = 0))
    (hi : i < 4*D.t) : D.b i ∈ D.vals ∧ D.b i ∉ D.pairs (D.d-1) ∧
      D.P 3 i ≤ 1 ∧ D.P 4 i = 0 := by
  have hd := D.deg_five
  have ha (k : ℕ) (hk : 3 < k) (hk' : k < D.d) : D.P k i = 0 := by
    exact D.vanish hk' (hi.trans_le (mul_le_mul_of_nonneg_right (by omega) D.tpos.le))
  refine ⟨mem_image_of_mem _ (D.light_at (j:=2) (by omega) (by omega) (by omega)),
    ?_,by omega,ha _ (by omega) (by omega)⟩
  intro hb
  rcases h₃ with he|⟨he,hl⟩
  · have hy : D.Level i 2 (D.P 2 i) := by
      refine ⟨by omega,by omega,by omega,rfl,?_⟩
      intro k hk hk'
      by_cases h : k=3
      · rwa [h]
      · exact ha k (by omega) hk'
    have := (D.pair_info (by omega) hy hb).2
    omega
  · have hy : D.Level i 3 1 := ⟨by omega,by omega,by omega,he,ha⟩
    have hx := ((D.pair_info (by omega) hy hb).2.resolve_right (by omega)).2
    have h := D.same_coord hx (j:=2) (by omega)
    norm_num at h
    omega

theorem bonus_missing {v : ℤ} (hv : v-D.t < D.r)
    (ha : v < D.t ∨ (D.t < 2*D.r ∨ (2*D.r ∈ D.U ∧ D.t < 3*D.r)))
    (h₂ : 2 ≤ (D.R 2).coeff v) :
    ∃ i, D.b i ∈ D.vals ∧ D.b i ∉ D.pairs (D.d-1) ∧ D.P 3 i ≤ 1 ∧ D.P 4 i = 0 := by
  have hd := D.deg_five
  have ht := D.before
  have hp := D.tpos
  have hx := D.at_offset (j:=2) (by omega) v
  norm_num at hx
  refine ⟨2*D.t+v,D.bonus_aux (by omega) ?_ (by omega)⟩
  rcases ha with hl|hl
  · exact .inl (D.vanish (by omega) (by norm_cast;omega))
  have h₃ := D.at_offset (j:=3) (by omega) (v-D.t)
  have h₄ := D.at_offset (j:=2) (by omega) D.t
  norm_num at h₃ h₄
  rw [show 3*D.t+(v-D.t)=2*D.t+v by omega,D.R_small (by omega) _ hv] at h₃
  rw [show 2*D.t+D.t=3*D.t by omega,D.R_t hl (by omega)] at h₄
  have := D.early_digit (i:=v-D.t) (by omega)
  omega

theorem bonus (ht : 2*D.r < D.t ∨ 2*D.r ∉ D.U) :
    ∃ i, D.b i ∈ D.vals ∧ D.b i ∉ D.pairs (D.d-1) ∧ D.P 3 i ≤ 1 ∧ D.P 4 i = 0 := by
  have hd := D.deg_five
  have hp := D.r_pos
  have hf := D.before
  by_cases h₂ : 2*D.r ∈ D.U
  · have ht' := ht.resolve_right (not_not.mpr h₂)
    by_cases h₃ : 3*D.r ∈ D.U
    · have he := (D.R_three ht' h₂).2 h₃
      let i := 3*D.t+3*D.r
      have hx : D.P 3 i = -1 := by simpa [i,he] using D.at_offset (j:=3) (by omega) (3*D.r)
      have hy := D.at_offset (j:=4) (by omega) (3*D.r-D.t)
      norm_num at hy
      rw [show 4*D.t+(3*D.r-D.t)=i by unfold i;omega,D.R_small (by omega) _ (by omega),
        D.P_zero (D.missing h₃) (by omega)] at hy
      have hz : D.Level i 3 (-1) := by
        refine ⟨by omega,by omega,by omega,hx,?_⟩
        intro k hk hk'
        by_cases h : k=4
        · rwa [h]
        exact D.vanish hk' (lt_of_lt_of_le (show i < 5*D.t by unfold i;omega)
          (mul_le_mul_of_nonneg_right (by omega) D.tpos.le))
      refine ⟨i,hz.mem,?_,by omega,hy⟩
      intro he'
      have := (D.pair_info (by omega) hz he').2
      omega
    have hn : D.t ≠ 3*D.r := by
      intro he
      have hz := D.flip.diff (x:=2*D.r) (y:=D.m-D.r)
        (by rw [D.flip_units];exact h₂) (by rw [D.flip_units];exact D.symmetry _ D.r_mem)
        (by have := D.three_r; omega)
      rw [show D.m-D.r-2*D.r=D.flip.t by change _=D.m-D.t;omega,D.flip.middle] at hz
      exact (sub_pos.mpr D.flip.wt.2).ne' hz
    exact D.bonus_missing (by omega) ((lt_or_gt_of_ne hn.symm).imp_right fun he ↦ .inr ⟨h₂,he⟩) ((D.R_three ht' h₂).1 h₃)
  · have := D.not_twice
    exact D.bonus_missing (by omega) (by omega) (D.r_missing h₂)

end Table
end LightLabel
