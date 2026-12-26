module
public import ArrowTime.Bank
@[expose] public section

/-! A block exists at every required alphabet size. Two applications
are hiding a prescribed input with a limited viewing budget and distinguishing
inputs when only a few child estimates are in doubt. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace ArrowTime.Bank
variable {I J : Type} [Fintype I] {k l d : ℕ}

theorem available (d : ℕ) (lpos : 0 < l) (ports : k ≤ 2*l)
    (points : Fintype.card I ≤ 2^l) :
    ∃ (A : Matrix (Rows d l) (I × Fin l) Bit) (f : Fin k ↪ Rows d l), Good A f d := by
  let K := GaloisField 2 l
  let : Fintype K := Fintype.ofFinite K
  have cap : Fintype.card K = 2^l := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 l lpos.ne'
  obtain ⟨α⟩ := Function.Embedding.nonempty_of_card_le (α := I) (β := K)
    (points.trans_eq cap.symm)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := Fin 2 × Fin l)
    (by simpa)
  let e : Fin 2 × Fin l ↪ Rows d l :=
    ⟨fun p => (Fin.natAdd d p.1,p.2),by
      rintro ⟨a,b⟩ ⟨c,z⟩ eq
      simpa using eq⟩
  let φ := (Module.finBasisOfFinrankEq Bit K (GaloisField.finrank 2 lpos.ne')).equivFun
  refine ⟨_,g.trans e,valid φ α α.injective _ ?_⟩
  intro i
  exact Nat.le_add_right d _

theorem enough_light (a : I → ℕ) (d t : ℕ)
    (small : ∑ i, a i < (Fintype.card I + 1 - d)*t) :
    d ≤ (univ.filter fun i => a i < t).card := by
  let S := univ.filter fun i => t ≤ a i
  have le : S.card * t ≤ ∑ i, a i := by
    calc
      _ = ∑ _i ∈ S, t := by simp
      _ ≤ ∑ i ∈ S, a i := sum_le_sum fun i hi => (mem_filter.mp hi).2
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have lt := Nat.lt_of_mul_lt_mul_right (le.trans_lt small)
  have eq : Sᶜ = univ.filter fun i => a i < t := by ext; simp [S]
  rw [← eq,card_compl]
  omega

variable {f : Fin k ↪ J} {A : Matrix J (I × Fin l) Bit}

theorem Good.hide (good : Good A f d) (a : I → ℕ) (t : ℕ)
    (small : ∑ i, a i < (Fintype.card I + 1 - (d+2))*t) (u : Word k) :
    ∃ x : I × Fin l → Bit, (∀ i, t ≤ a i → ∀ j, x (i,j) = 0) ∧ A.mulVec x = pad f u := by
  obtain ⟨x,h,e⟩ := good.fill _ (enough_light a _ _ small) u
  exact ⟨x,fun i hi => h i (by simp [hi.not_gt]),e⟩

theorem Good.unique (good : Good A f d) (S T : Finset I) (small : S.card + T.card ≤ d)
    {u v : Word k} {x y : I × Fin l → Bit}
    (same : ∀ i, i ∉ S → i ∉ T → ∀ j, x (i,j) = y (i,j))
    (hx : A.mulVec x = pad f u) (hy : A.mulVec y = pad f v) : u = v := by
  apply sub_eq_zero.mp
  refine good.detect (S ∪ T) ((card_union_le _ _).trans small) (u-v) (x-y) ?_ ?_
  · intro i hi j
    obtain ⟨hs,ht⟩ := not_or.mp (mt mem_union.mpr hi)
    exact sub_eq_zero.mpr (same i hs ht j)
  · rw [mulVec_sub,hx,hy]
    funext i
    by_cases h : ∃ a, f a = i
    · obtain ⟨a,rfl⟩ := h
      simp only [Pi.sub_apply,pad_read]
    · simp [pad,Function.extend_apply' _ _ _ h]

end ArrowTime.Bank
