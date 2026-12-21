module

public import LightLabel.Initial

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem prior {k : ℤ} (h : ∀ i < k, i ∈ D.U ↔ i ∈ D.flip.U) :
    Starts (D.starU-D.Ux) k := by
  intro i hi
  rw [D.flip_pattern,Ux,Ux,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    pattern_coeff,pattern_coeff]
  simp only [h _ hi,sub_self]

theorem common {k : ℤ} (h : ∀ i < k, i ∈ D.U ↔ i ∈ D.flip.U)
    (hk : k ∈ D.U ∨ k ∈ D.flip.U) : (D.Ux*D.p 0).coeff k = D.Ux.coeff k := by
  have hd := D.two_le
  have vanish (u : ℤ) (hu : u ∈ D.U) (hne : u ≠ k) : (D.p 0).coeff (k-u) = 0 := by
    have hj : 0 < D.d := by omega
    rw [D.p_at hj]
    apply D.P_zero _ hj
    rcases lt_or_gt_of_ne hne with hl|hl
    · rcases hk with hv|hv
      · exact D.diff hu hv hne
      · have hm := (D.flipped k).mp hv
        have hn := (D.flipped u).mp ((h _ hl).mp hu)
        rw [show k-u=(D.m-u)-(D.m-k) by omega]
        exact D.diff hm hn (by omega)
    · exact D.neg _ (by omega)
  rw [Ux,pattern_mul,pattern_coeff]
  by_cases he : k ∈ D.U
  · rw [sum_eq_single_of_mem _ he vanish,sub_self,D.p_at (by omega),
      D.P_one D.start,ite_eq_left he]
  · rw [ite_eq_right he]
    exact sum_eq_zero fun u hu ↦ vanish u hu (fun e ↦ he (e ▸ hu))

theorem initial_agree (ht : D.t < D.m-D.t) (k : ℤ) (hk : k ≤ D.m-k) :
    k ∈ D.U ↔ k ∈ D.flip.U := by
  induction k using (measure Int.toNat).wf.induction with
  | h k ih =>
    by_cases hn : k ≤ 0
    · rcases hn.eq_or_lt with rfl|hn
      · exact iff_of_true D.zero D.flip.zero
      · exact iff_of_false (fun hu ↦ hn.not_ge (D.first _ hu))
          (fun hu ↦ hn.not_ge (D.flip.first _ hu))
    have hp (i : ℤ) (hi : i < k) : i ∈ D.U ↔ i ∈ D.flip.U :=
      ih i (show i.toNat < k.toNat by omega) (by omega)
    have hi := D.early_diff (k:=k) (by omega) (D.prior hp)
    have hd := D.two_le
    have hb := D.J_binary k
    constructor
    · intro h
      by_contra he
      rw [D.common hp (.inl h),D.flip_pattern,Ux,Ux,pattern_coeff,pattern_coeff,
        ite_eq_left h,ite_eq_right he] at hi
      simp only [zero_sub,mul_neg,mul_one] at hi
      omega
    · intro h
      by_contra he
      rw [D.common hp (.inr h),D.flip_pattern,Ux,Ux,pattern_coeff,pattern_coeff,
        ite_eq_left h,ite_eq_right he] at hi
      simp only [sub_zero,mul_one] at hi
      omega

theorem symmetry : D.symmetric := by
  apply D.orient
  intro T ht u hu
  by_cases h : u ≤ T.m-u
  · exact (T.flipped u).mp ((T.initial_agree ht u h).mp hu)
  · apply (T.initial_agree ht (T.m-u) (by omega)).mpr
    rw [T.flipped,sub_sub_cancel]
    exact hu

end Table

end LightLabel
