module

public import DiceCrossing.LetacRolls.Ratio

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset Polynomial

def base (A : Die) := A.labels.min' A.nonempty

def mask (A : Die) (f : ℤ → ℚ) := Encoding.encode A.labels (base A) f

def project (B : Die) (f : Probe) := mask B (fun i ↦ f (B.weight i))

def shift (a : ℝ) (f : Probe) : Probe := f.comp (LinearMap.mulLeft ℚ a)

@[simp] theorem shift_apply (a x : ℝ) (f : Probe) : shift a f x = f (a*x) := rfl

theorem convolution (A B : Die) (u v : ℤ → ℚ) {k : ℤ} (hk : base A + base B ≤ k) :
    (mask A u * mask B v).coeff (k-(base A + base B)).toNat =
      ∑ t ∈ pairs A B k, u t.1 * v t.2 := by
  let f (t : ℤ × ℤ) :=
    monomial (t.1-base A).toNat (u t.1) * monomial (t.2-base B).toNat (v t.2)
  have hp : mask A u * mask B v = ∑ t ∈ A.labels ×ˢ B.labels, f t := by
    simp only [mask,Encoding.encode,sum_mul,mul_sum,sum_product,f]
    rw [sum_comm]
  rw [hp,finsetSum_coeff,pairs,sum_filter]
  apply sum_congr rfl
  rintro ⟨i,j⟩ ht
  obtain ⟨hi,hj⟩ := mem_product.mp ht
  have : base A ≤ i := A.labels.min'_le _ hi
  have : base B ≤ j := B.labels.min'_le _ hj
  simp only [f,monomial_mul_monomial,coeff_monomial,Finsupp.single_apply]
  split_ifs <;> try rfl
  all_goals omega

variable {A B : Die} {a : ℝ}

structure Chart (A : Die) (a : ℝ) where
  u : ℤ → ℚ
  v : ℤ → ℚ
  formula : ∀ i ∈ A.labels, A.weight i = (u i:ℝ) + v i*a
  basis : free a
  occurs : ∃ i ∈ A.labels, A.weight i = a

theorem Chart.projection (c : Chart A a) (h : uniform A B) {f : Probe} (hf : f 1 = 0) :
    mask A c.u * project B f + mask A c.v * project B (shift a f) = 0 := by
  ext n
  let k := (n:ℤ) + (base A + base B)
  have hk : base A + base B ≤ k := by unfold k;omega
  have he : (k-(base A + base B)).toNat = n := by unfold k;omega
  rw [coeff_add,coeff_zero,← he,project,project,convolution _ _ _ _ hk,
    convolution _ _ _ _ hk,← sum_add_distrib]
  by_cases hn : (pairs A B k).Nonempty
  · rw [← hf,← h.normalized hn,_root_.map_sum]
    refine sum_congr rfl ?_
    rintro ⟨i,j⟩ ht
    simp only [c.formula i (mem_pairs.mp ht).1,add_mul,shift_apply,smul_mul_assoc,
      ← Rat.smul_def,map_add,map_smul,smul_eq_mul]
  simp [not_nonempty_iff_eq_empty.mp hn]

theorem Chart.nonzero (c : Chart A a) : mask A c.v ≠ 0 := by
  obtain ⟨i,hi,he⟩ := c.occurs
  intro hz
  have hr := Encoding.read (base:=base A) (fun _ hj ↦ A.labels.min'_le _ hj) hi c.v
  change (mask A c.v).coeff _ = _ at hr
  rw [hz,coeff_zero] at hr
  exact c.basis.irrational ⟨c.u i,by simpa [←hr] using (c.formula i hi).symm.trans he⟩

theorem Chart.symmetry (c : Chart A a) (h : uniform A B) {f g : Probe}
    (hf : f 1 = 0) (hg : g 1 = 0) :
    project B f * project B (shift a g) = project B g * project B (shift a f) := by
  apply mul_left_cancel₀ c.nonzero
  linear_combination project B f * c.projection h hg - project B g * c.projection h hf

end Letac.Rolls
