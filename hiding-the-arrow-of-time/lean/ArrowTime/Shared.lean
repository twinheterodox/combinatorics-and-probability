module
public import ArrowTime.Noisy
@[expose] public section

/-! Shared fresh randomness on a rectangle. Each site draws an independent
seed from its own finite law. The updates may use overlapping neighborhoods
of both the old frame and the collection of fresh seeds. -/

noncomputable section
open Finset
namespace ArrowTime

variable {w L r k : ℕ} {S : Site w L → Type} [∀ i, Fintype (S i)]

structure SeedLaw (S : Site w L → Type) [∀ i, Fintype (S i)] where
  weight : ∀ i, S i → ℝ
  nonneg : ∀ i z, 0 ≤ weight i z
  total : ∀ i, ∑ z, weight i z = 1

namespace SeedLaw
variable (ν : SeedLaw S)

def mass (z : ∀ i, S i) : ℝ := ∏ i, ν.weight i (z i)

theorem mass_nonneg (z : ∀ i, S i) : 0 ≤ ν.mass z :=
  prod_nonneg fun i _ => ν.nonneg i (z i)

theorem mass_total : ∑ z, ν.mass z = 1 := by
  unfold mass
  rw [← Fintype.prod_sum ν.weight]
  exact prod_eq_one fun i _ => ν.total i

end SeedLaw

structure SharedRule (S : Site w L → Type) [∀ i, Fintype (S i)] (r : ℕ)
    extends SeedLaw S where
  update : Frame w L → (∀ i, S i) → Frame w L
  nearby : ∀ i x x' z z', Agrees (neighborhood r i) x x' →
    (∀ j ∈ neighborhood r i, z j = z' j) → update x z i = update x' z' i

namespace SharedRule

variable (a : SharedRule S r)

def transition (x : Frame w L) : Frame w L → ℝ := noisy a.mass (a.update x)

theorem transition_total (x : Frame w L) : ∑ y, a.transition x y = 1 :=
  noisy_total _ _ a.mass_total

theorem transition_bounds (x y : Frame w L) :
    (1/100 : ℝ)^(w*L) ≤ a.transition x y ∧ a.transition x y ≤ (99/100 : ℝ)^(w*L) := by
  simpa only [transition, Site, Fintype.card_prod, Fintype.card_fin] using
    noisy_bounds _ (a.update x) a.mass_total a.mass_nonneg y

theorem positive (x y : Frame w L) : 0 < a.transition x y :=
  lt_of_lt_of_le (by positivity) (a.transition_bounds x y).1

def joint (π : Frame w L → ℝ) (x y : Frame w L) : ℝ := π x * a.transition x y

structure Stationary (π : Frame w L → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ π x
  total : ∑ x, π x = 1
  stationary : ∀ y, ∑ x, π x * a.transition x y = π y

variable {a} {π : Frame w L → ℝ}

theorem Stationary.pos (h : a.Stationary π) (y : Frame w L) : 0 < π y := by
  have b := pow_pos (by norm_num : (0 : ℝ) < 1/100) (w*L)
  calc
    0 < (1/100 : ℝ)^(w*L) := b
    _ = ∑ x, π x * (1/100 : ℝ)^(w*L) := by rw [← sum_mul, h.total, one_mul]
    _ ≤ ∑ x, π x * a.transition x y := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (a.transition_bounds x y).1 (h.nonneg x)
    _ = π y := h.stationary y

theorem Stationary.joint_pos (h : a.Stationary π) (x y) : 0 < a.joint π x y :=
  mul_pos (h.pos x) (a.positive x y)

theorem joint_row (a : SharedRule S r) (π : Frame w L → ℝ) (x : Frame w L) :
    ∑ y, a.joint π x y = π x := by
  simp only [joint, ← mul_sum, a.transition_total, mul_one]

theorem Stationary.marginals (h : a.Stationary π) (x : Frame w L) :
    ∑ y, a.joint π x y = ∑ y, a.joint π y x :=
  (a.joint_row π x).trans (h.stationary x).symm

theorem Stationary.mass (h : a.Stationary π) : ∑ x, ∑ y, a.joint π x y = 1 := by
  simp_rw [joint_row]
  exact h.total

end SharedRule

theorem neighborhood_self (r : ℕ) (i : Site w L) : i ∈ neighborhood r i :=
  mem_filter.mpr ⟨band_self r i, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

def PrivateRule.shared (a : PrivateRule S r) : SharedRule S r where
  weight := a.weight
  nonneg := a.nonneg
  total := a.total
  update x z i := a.update i x (z i)
  nearby := by
    intro i x x' z z' hx hz
    rw [a.nearby i x x' hx, hz i (neighborhood_self r i)]

theorem PrivateRule.shared_eq (a : PrivateRule S r) :
    a.shared.transition = a.transition := rfl

namespace LayerSwap

variable (p : LayerSwap w L) (ν : SeedLaw S) (sample : (∀ i, S i) → Frame w L)

structure Local (r : ℕ) : Prop where
  swap : ∀ i, p.site i ∈ neighborhood r i
  clean : ∀ i z z', (∀ j ∈ neighborhood r i, z j = z' j) → sample z i = sample z' i

def rule (loc : p.Local sample r) : SharedRule S r where
  toSeedLaw := ν
  update x z := maskPerm (p.act x) (sample z)
  nearby := by
    intro i x x' z z' hx hz
    simp only [maskPerm_apply, act_apply, hx _ (loc.swap i), loc.clean i z z' hz]

theorem rule_kernel (loc : p.Local sample r) :
    (p.rule ν sample loc).transition = p.kernel (noisy ν.mass sample) := by
  funext x y
  unfold SharedRule.transition kernel noisy
  refine sum_congr rfl fun z _ => ?_
  change ν.mass z * noiseLaw (maskPerm (p.act x) (sample z)) y =
    ν.mass z * noiseLaw (sample z) (maskPerm (p.act x) y)
  rw [← noiseLaw_mask (p.act x) (sample z) (maskPerm (p.act x) y), maskPerm_twice]

theorem rule_stationary (loc : p.Local sample r) :
    (p.rule ν sample loc).Stationary (fun _ => uniformMass (Frame w L)) := by
  refine ⟨fun _ => (uniformMass_pos _).le, uniformMass_sum _, ?_⟩
  rw [p.rule_kernel]
  exact p.stationary _ (noisy_total _ _ ν.mass_total)

theorem rule_blind (loc : p.Local sample r) (masks : p.CleanMasks ν.mass sample k) :
    Blind (fun _ => uniformMass (Frame w L)) (p.rule ν sample loc).transition k := by
  rw [p.rule_kernel]
  exact p.blind_noisy _ _ masks

end LayerSwap
end ArrowTime
