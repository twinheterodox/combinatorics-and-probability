module

public import LightLabel.Offsets

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

open LaurentPolynomial
namespace Table
variable (D : Table)

theorem star_eq : D.starU = D.Ux := by
  rw [D.flip_pattern,Ux,Ux]
  congr 1
  ext u
  rw [D.flipped]
  exact ⟨fun h ↦ by simpa using D.symmetry _ h,D.symmetry _⟩

def changeAt (l : ℕ) (a : ℕ → ℤ) : Poly :=
  ∑ j ∈ range D.d, C (a j) * ((T D.s^(j+l)-T D.t^(j+l))*D.R j)

theorem change_first :
    D.J-D.cx = D.changeAt 1 (fun j ↦ D.e (j+1)) := by
  rw [J,star_eq,D.factor,norm,norm,add_mul,add_mul,add_sub_add_left_eq_sub,
    sum_mul,sum_mul,← sum_sub_distrib,changeAt]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [D.R_H j (mem_range.mp hj)]
  change C _ * T D.s ^ _ * _ * _ - _ = _
  ring

theorem change_coeff (l : ℕ) (a : ℕ → ℤ) (n : ℤ) :
    (D.changeAt l a).coeff n =
      ∑ j ∈ range D.d, a j * ((D.R j).coeff (n-↑(j+l)*D.s) -
        (D.R j).coeff (n-↑(j+l)*D.t)) := by
  simp only [changeAt,sum_coeff,scale_coeff,sub_mul,
    AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,T_pow,shift_coeff]

theorem support_shift {l k : ℕ} (hl : 0 < l) (ht : D.t < D.s)
    {a : ℕ → ℤ} (ha : ∀ j < k, a j = 0) (hk : k < D.d)
    (v : ℤ) (hv : v = 0 ∨ v = D.r) :
    (D.changeAt l a).coeff (↑(k+l)*D.t+v) =
      a k * ((D.R k).coeff (v-↑(k+l)*D.delta) - (D.R k).coeff v) := by
  rw [change_coeff,sum_eq_single_of_mem k (mem_range.mpr hk)]
  · rw [show ↑(k+l)*D.t+v-↑(k+l)*D.s = v-↑(k+l)*D.delta by unfold delta; ring,
      add_sub_cancel_left]
  intro j hj he
  have hd := mem_range.mp hj
  rcases lt_or_gt_of_ne he with h|h
  · rw [ha _ h,zero_mul]
  have ht₀ := D.tpos
  have hs := D.spos
  have hv' : v < D.s := hv.elim (fun h ↦ h.symm ▸ hs) (fun h ↦ h.symm ▸ D.r_lt_s ht)
  have hb : ↑(k+l)*D.t+v-↑(j+l)*D.s < 0 := by
    have h₁ : (↑(k+l):ℤ)*D.t ≤ ↑(k+l)*D.s :=
      mul_le_mul_of_nonneg_left ht.le (by omega)
    have h₂ : ((↑(k+l):ℤ)+1)*D.s ≤ ↑(j+l)*D.s :=
      mul_le_mul_of_nonneg_right (by omega) hs.le
    nlinarith
  rw [D.R_low hd _ hb]
  have he' : ↑(k+l)*D.t+v-↑(j+l)*D.t = v-↑(j-k)*D.t := by
    rw [Nat.cast_sub h.le]
    push_cast
    ring
  rw [he']
  rcases hv with rfl|rfl
  · rw [D.R_low hd _ (sub_neg.mpr (mul_pos (by omega) ht₀)),sub_zero,mul_zero]
  · rw [D.R_before hd _ (by omega),sub_zero,mul_zero]

theorem comparison {l k : ℕ} (hl : 0 < l) (ht : D.t < D.s)
    {a : ℕ → ℤ} (ha : ∀ j < k, a j = 0) (hk : k < D.d) :
    (D.changeAt l a).coeff (↑(k+l)*D.t) = -a k ∧
    (D.changeAt l a).coeff (↑(k+l)*D.t+D.r) =
      a k * (D.J.coeff (D.r-↑(k+l)*D.delta)+k) := by
  have hpos : 0 < (↑(k+l):ℤ)*D.delta := mul_pos (by omega) (sub_pos.mpr ht)
  constructor
  · have he := D.support_shift hl ht ha hk 0 (.inl rfl)
    rw [add_zero,D.R_low hk _ (sub_neg.mpr hpos),D.R_zero k hk] at he
    simpa using he
  · rw [D.support_shift hl ht ha hk _ (.inr rfl),D.R_gap hk,
      D.R_J ht hk _ (sub_lt_self _ hpos),sub_neg_eq_add]

end Table

end LightLabel
