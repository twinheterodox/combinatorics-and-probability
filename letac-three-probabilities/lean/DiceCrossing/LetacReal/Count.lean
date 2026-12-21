module

public import DiceCrossing.LetacReal.Energy

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die}

theorem uniform.flat (h : uniform A B) (bound : (diffs A B).card ≤ (sums A B).card)
    {i j : ℤ} (hi : i ∈ A.labels) (hj : j ∈ B.labels) : diffMass A B (i-j)=1 := by
  obtain ⟨e,f⟩ := h.energy
  have le : ((diffs A B).card:ℝ) ≤ (sums A B).card := by exact_mod_cast bound
  have he : ∑ k ∈ diffs A B, (diffMass A B k-1)^2 ≤ 0 := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_one,← mul_sum,e,f,one_pow,
      sum_const,nsmul_eq_mul]
    linarith
  have hm : i-j ∈ diffs A B := mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩
  have hp := single_le_sum (f:=fun k ↦ (diffMass A B k-1)^2) (fun _ _ ↦ sq_nonneg _) hm
  nlinarith

theorem uniform.another (h : uniform A B) (bound : (diffs A B).card ≤ (sums A B).card)
    {i j : ℤ} (hi : i ∈ A.labels) (hj : j ∈ B.labels)
    (hlt : A.weight i * B.weight j < 1) :
    ∃ x y, x ∈ A.labels ∧ y ∈ B.labels ∧ x-y=i-j ∧ x ≠ i ∧
      (x ∈ A.light ∨ y ∈ B.light) := by
  let D := diagonal A B (i-j)
  have hp : (i,j) ∈ D := mem_diagonal.mpr ⟨hi,hj,rfl⟩
  have ht := h.flat bound hi hj
  unfold diffMass at ht
  have ne : (D.erase (i,j)).Nonempty := by
    by_contra hn
    have he : D={(i,j)} := by rw [← insert_erase hp,not_nonempty_iff_eq_empty.mp hn];rfl
    change diagonal _ _ _ = _ at he
    rw [he,sum_singleton] at ht
    exact hlt.ne ht
  obtain ⟨⟨x,y⟩,hm⟩ := ne
  obtain ⟨hn,hm⟩ := mem_erase.mp hm
  obtain ⟨hx,hy,he⟩ := mem_diagonal.mp hm
  refine ⟨x,y,hx,hy,he,fun e ↦ hn (Prod.ext e (by dsimp;omega)),?_⟩
  by_contra! n
  have hs := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℤ × ℤ ↦ A.weight p.1*B.weight p.2)
    (insert_subset hm (singleton_subset_iff.mpr hp)) (fun p hq _ ↦ by
      obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hq).1
      exact mul_nonneg (h.weight_range a).1.le (h.swap.weight_range b).1.le)
  rw [Finset.sum_pair hn] at hs
  dsimp only at hs
  rw [h.unit hx n.1,h.swap.unit hy n.2] at hs
  change _ ≤ diffMass A B (i-j) at hs
  rw [h.flat bound hi hj] at hs
  linarith [mul_pos (h.weight_range hi).1 (h.swap.weight_range hj).1]

theorem uniform.count (h : uniform A B) (hu : ¬ A.fair ∨ ¬ B.fair) :
    (sums A B).card < (diffs A B).card := by
  have ha : ¬ A.fair := hu.elim id (mt h.fair_iff.mp)
  have hA := card_pos.mp (Nat.pos_of_ne_zero (mt A.fair_iff.mpr ha))
  have hB : B.light.Nonempty := (h.partner hA).imp (fun _ e ↦ e.1)
  let l := A.labels.min' A.nonempty
  let m := B.labels.max' B.nonempty
  let i := A.light.min' hA
  let j := B.light.max' hB
  have hl : l ∈ A.labels := min'_mem ..
  have hm : m ∈ B.labels := max'_mem ..
  have hi : i ∈ A.light := min'_mem ..
  have hj : j ∈ B.light := max'_mem ..
  have ul := (h.maximal (least A B)).1
  have um := (h.maximal (greatest A B)).2
  by_contra! bound
  obtain ⟨x,y,hx,hy,ex,hxi,hxy⟩ := h.another bound (mem_filter.mp hi).1 hm
    (by rw [h.swap.unit hm um,mul_one];exact (h.fraction hi).2)
  obtain ⟨u,v,hu,hv,eu,hul,huv⟩ := h.another bound hl (mem_filter.mp hj).1
    (by rw [h.unit hl ul,one_mul];exact (h.swap.fraction hj).2)
  have : y ≤ m := B.labels.le_max' _ hy
  have : l ≤ u := A.labels.min'_le _ hu
  have yl : y ∈ B.light := hxy.resolve_left fun e ↦ by
    have : i ≤ x := A.light.min'_le _ e
    omega
  have uL : u ∈ A.light := huv.resolve_right fun e ↦ by
    have : v ≤ j := B.light.le_max' _ e
    omega
  have : y ≤ j := B.light.le_max' _ yl
  have : i ≤ u := A.light.min'_le _ uL
  have : l ≤ x := A.labels.min'_le _ hx
  have : v ≤ m := B.labels.le_max' _ hv
  have pair : (i,j) ∈ pairs A B (l+m) :=
    mem_pairs.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hj).1,by omega⟩
  rw [h.unique (mem_pairs.mpr ⟨hl,hm,rfl⟩) ul um,mem_singleton] at pair
  have hu : l ∉ A.light := ul
  exact hu ((Prod.mk.inj pair).1 ▸ hi)

end Letac
