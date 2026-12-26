module
public import ArrowTime.Slab
public import ArrowTime.Messages
@[expose] public section

/-! Shift the boundaries for seeds by r columns relative to output
boundaries. All sets are intersected with the actual screen, including
the shorter final block. -/

noncomputable section
open Finset
namespace ArrowTime
variable {w L r : ℕ}

def blocks (r i s : ℕ) : Finset (Site w L) :=
  univ.filter fun j => i * (2*r) ≤ j.2.val ∧ j.2.val < (i+s) * (2*r)

theorem mem_blocks (r i s : ℕ) (j : Site w L) :
    j ∈ blocks r i s ↔ i * (2*r) ≤ j.2.val ∧ j.2.val < (i+s) * (2*r) := by
  simp [blocks]

theorem blocks_card (r i s : ℕ) : (blocks r i s : Finset (Site w L)).card ≤ w * (s * (2*r)) := by
  apply columns_card _ (i * (2*r)) (s * (2*r))
  intro j hj
  rwa [mem_blocks, Nat.add_mul] at hj

theorem blocks_empty (r i : ℕ) : (blocks r i 0 : Finset (Site w L)) = ∅ := by
  ext j
  simp only [mem_blocks, Nat.add_zero, notMem_empty, iff_false]
  omega

theorem blocks_cover {m : ℕ} (cover : L ≤ m * (2*r)) :
    (blocks r 0 m : Finset (Site w L)) = univ := by
  ext j
  simp only [mem_blocks, zero_mul, zero_add, mem_univ, iff_true]
  omega

theorem blocks_append (r i s : ℕ) :
    (blocks r i (s+1) : Finset (Site w L)) = blocks r i 1 ∪ blocks r (i+1) s ∧
      Disjoint (blocks r i 1 : Finset (Site w L)) (blocks r (i+1) s) := by
  constructor
  · ext j
    simp only [mem_union, mem_blocks, Nat.add_mul, one_mul]
    omega
  · apply disjoint_left.mpr
    intro j hj hk
    rw [mem_blocks] at hj hk
    omega

def edge (r i : ℕ) : Finset (Site w L) := cut 0 (i * (2*r) + r)

theorem mem_edge (r i : ℕ) (j : Site w L) :
    j ∈ edge r i ↔ j.2.val < i * (2*r) + r := by simp [edge, mem_cut]

theorem edge_mono (r i : ℕ) : (edge r i : Finset (Site w L)) ⊆ edge r (i+1) := by
  intro j hj
  rw [mem_edge] at hj ⊢
  rw [Nat.succ_mul]
  omega

theorem block_left {i : ℕ} {j : Site w L} (hj : j ∈ blocks r i 1) :
    neighborhood r j ⊆ edge r (i+1) := by
  intro u hu
  have := nearby_col j u hu
  rw [mem_blocks] at hj
  rw [mem_edge]
  omega

theorem tail_right {i s : ℕ} {j : Site w L} (hj : j ∈ blocks r (i+1) s)
    (u : Site w L) (hu : u ∈ neighborhood r j) : u ∉ edge r i := by
  have := nearby_col j u hu
  rw [mem_blocks, Nat.succ_mul] at hj
  rw [mem_edge]
  omega

def attenuation (w r : ℕ) : ℝ := (99⁻¹ : ℝ)^(2*r*w)

theorem attenuation_pos (w r : ℕ) : 0 < attenuation w r := by unfold attenuation; positivity

theorem attenuation_le (w r : ℕ) : attenuation w r ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

namespace SharedRule
variable {S : Site w L → Type} [∀ i, Fintype (S i)]
variable (a : SharedRule S r) (x y : Frame w L)

def scaled (T : Finset (Site w L)) (z : ∀ i, S i) : ℝ :=
  ∏ j ∈ T, channel (a.update x z j) (y j) / (99/100)

theorem scaled_eq (T : Finset (Site w L)) (z : ∀ i, S i) :
    a.scaled x y T z = a.emission x y T z / (99/100)^T.card := by
  rw [scaled, prod_div_distrib, prod_const]
  rfl

theorem scaled_bounds (i : ℕ) (z : ∀ i, S i) :
    attenuation w r ≤ a.scaled x y (blocks r i 1) z ∧ a.scaled x y (blocks r i 1) z ≤ 1 := by
  have size : (blocks r i 1 : Finset (Site w L)).card ≤ 2*r*w := by
    simpa only [one_mul, mul_comm w] using (blocks_card (w := w) (L := L) r i 1)
  rw [a.scaled_eq]
  obtain ⟨hl,hu⟩ := a.emission_bounds x y (blocks r i 1) z
  refine ⟨?_,(div_le_one (by positivity)).mpr hu⟩
  calc
    _ ≤ (99⁻¹ : ℝ)^(blocks r i 1 : Finset (Site w L)).card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) size
    _ = (1/100 : ℝ)^(blocks r i 1 : Finset (Site w L)).card /
        (99/100 : ℝ)^(blocks r i 1 : Finset (Site w L)).card := by
          rw [← div_pow]; norm_num
    _ ≤ _ := div_le_div_of_nonneg_right hl (by positivity)

theorem scaled_seed (T : Finset (Site w L)) (z t : ∀ i, S i)
    (h : ∀ i ∈ T, ∀ j ∈ neighborhood r i, z j = t j) :
    a.scaled x y T z = a.scaled x y T t := by
  refine prod_congr rfl fun i hi => ?_
  rw [a.nearby i x x z t (fun _ _ => rfl) (h i hi)]

theorem scaled_append (i s : ℕ) (z : ∀ i, S i) :
    a.scaled x y (blocks r i (s+1)) z =
    a.scaled x y (blocks r i 1) z * a.scaled x y (blocks r (i+1) s) z := by
  obtain ⟨e,dis⟩ := blocks_append (w := w) (L := L) r i s
  rw [e]
  exact prod_union dis

def strip : Strip.Chain (∀ i, S i) (attenuation w r) where
  ν := a.mass
  nonneg := a.mass_nonneg
  total := a.mass_total
  K i z t := a.scaled x y (blocks r i 1) (SeedLaw.splice (edge r i) z t)
  pos := attenuation_pos w r
  le := attenuation_le w r
  lower i _ _ := (a.scaled_bounds x y i _).1
  upper i _ _ := (a.scaled_bounds x y i _).2

end SharedRule
end ArrowTime
