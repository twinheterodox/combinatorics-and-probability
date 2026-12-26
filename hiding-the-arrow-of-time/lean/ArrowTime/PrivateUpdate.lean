module
public import ArrowTime.Response
public import ArrowTime.Refresh
public import ArrowTime.Shared
@[expose] public section

/-! Range L with only a private fair seed at each site. The response
sites ignore that seed and use the old sources. All other sites refresh. -/

noncomputable section
open Finset
open scoped Classical
namespace ArrowTime
variable {w L k : ℕ}

theorem full_range (shape : w ≤ L) (i j : Site w L) : j ∈ neighborhood L i := by
  simp only [neighborhood,band,mem_filter,mem_univ,true_and]
  omega

theorem noiseLaw_symm {I : Type} [Fintype I] (x y : I → Bool) :
    noiseLaw x y = noiseLaw y x := by
  unfold noiseLaw
  apply prod_congr rfl
  intro i _
  exact if_congr eq_comm rfl rfl

namespace Response
variable {I J C : Type} [Fintype I] [Fintype J] (a : Response w L I J C)

def update (p : Site w L) (x : Frame w L) (b : Bool) : Bool :=
  Sum.elim (a.predict x) (fun _ => b) (a.slots.symm p)

def rule (shape : w ≤ L) : PrivateRule (fun _ : Site w L => Bool) L where
  weight _ _ := 1/2
  nonneg := by intros; norm_num
  total := by intro; rw [Fintype.sum_bool]; norm_num
  update := a.update
  nearby := by
    intro i x y h
    rw [show x = y from funext fun j => h j (full_range shape i j)]

theorem response_factor (shape : w ≤ L) (x y : Frame w L) (j : J) :
    bitWeight ((a.rule shape).prob (a.slots (.inl j)) x) (y (a.slots (.inl j))) =
      channel (a.predict x j) (a.reply y j) := by
  rw [← PrivateRule.average,Fintype.sum_bool]
  simp only [rule,update,Equiv.symm_apply_apply,Sum.elim_inl,reply,unpair_fst]
  ring

theorem fresh_factor (shape : w ≤ L) (x y : Frame w L) (i : C) :
    bitWeight ((a.rule shape).prob (a.slots (.inr i)) x) (y (a.slots (.inr i))) = 1/2 := by
  rw [← PrivateRule.average,Fintype.sum_bool]
  simp only [rule,update,Equiv.symm_apply_apply,Sum.elim_inr]
  cases y (a.slots (.inr i)) <;> norm_num [channel]

variable [Fintype C] [DecidableEq C] [DecidableEq J]

def kernel (x y : Frame w L) : ℝ :=
  noiseLaw (a.predict x) (a.reply y) * uniformMass (C → Bool)

omit [DecidableEq J] in
theorem rule_eq (shape : w ≤ L) : (a.rule shape).transition = a.kernel := by
  funext x y
  rw [PrivateRule.transition_factor, ← Equiv.prod_comp a.slots
    (fun i => bitWeight ((a.rule shape).prob i x) (y i)), Fintype.prod_sum_type]
  simp only [response_factor,fresh_factor,prod_const,card_univ,kernel,noiseLaw]
  simp [uniformMass]

theorem kernel_mean (x : Frame w L) (f : (J → Bool) → ℝ) :
    ∑ y, a.kernel x y * f (a.reply y) = ∑ z, noiseLaw (a.predict x) z * f z := by
  calc
    _ = ∑ z : (J → Bool) × (C → Bool),
        noiseLaw (a.predict x) z.1 * uniformMass (C → Bool) * f z.1 :=
      Fintype.sum_equiv (unpair a.slots) _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun _ _ => ?_
      dsimp only
      rw [← sum_mul, ← mul_sum,uniformMass_sum,mul_one]

theorem kernel_total (x : Frame w L) : ∑ y, a.kernel x y = 1 := by
  simpa only [mul_one,noiseLaw_total] using a.kernel_mean x (fun _ => 1)

variable [DecidableEq I]

theorem refresh (small : 16 * k ≤ Fintype.card I) :
    Refresh (uniformMass (Frame w L)) a.kernel k := by
  intro S hs f y
  let m (x : Frame w L) := if Agrees S f x then uniformMass (Frame w L) else 0
  have fixed (x z : Frame w L) (h : Agrees S x z) (_ : a.reply z = a.reply x) :
      m z = m x := by
    exact if_congr ⟨fun g i hi => (g i hi).trans (h i hi).symm,
      fun g i hi => (g i hi).trans (h i hi)⟩ rfl rfl
  have eq := a.predict_mean S ((Nat.mul_le_mul_left 16 hs).trans small) m fixed
    (fun q => noiseLaw (a.reply y) q * uniformMass (C → Bool))
  rw [← mul_sum,← sum_mul,noiseLaw_total,one_mul, ← uniform_prod,
      ← uniform_congr (unpair a.slots)] at eq
  refine Eq.trans ?_ eq
  apply sum_congr rfl
  intro x _
  simp only [m, kernel, noiseLaw_symm (a.reply y),ite_mul,zero_mul]

theorem stationary (shape : w ≤ L) :
    (a.rule shape).shared.Stationary (fun _ => uniformMass (Frame w L)) := by
  refine ⟨fun _ => (uniformMass_pos _).le,uniformMass_sum _,?_⟩
  rw [PrivateRule.shared_eq,rule_eq]
  intro y
  have h := a.refresh (k := 0) (by simp) ∅ (by simp) (fun _ => false) y
  simpa only [Agrees,notMem_empty,IsEmpty.forall_iff,implies_true,↓reduceIte,evidence,
    uniformMass_sum,one_mul] using h

theorem blind (shape : w ≤ L) (small : 16 * k ≤ Fintype.card I) :
    Blind (fun _ => uniformMass (Frame w L)) (a.rule shape).transition k := by
  rw [rule_eq]
  exact (a.refresh small).adaptive

end Response
end ArrowTime
