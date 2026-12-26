module
public import ArrowTime.Tile
@[expose] public section

/-! A lightly read tile can absorb either offset by changing its private
random bits. Count only the remaining tiles against the outer budget. -/

noncomputable section
open Finset
namespace ArrowTime.Code
variable {B I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (A : I → Option J → Bit)

def pack (b : Bit) (x : J → Bit) : Option J → Bit := fun j => j.elim b x

omit [Fintype J] [DecidableEq J] in
theorem pack_add (a b : Bit) (x y : J → Bit) :
    pack (a+b) (x+y) = pack a x + pack b y := by
  funext j
  cases j <;> rfl

theorem erase_offset (h : Good A) (T : Finset I) (m : Bit)
    (small : Fintype.card I < 16 * T.card → m = 0) :
    ∃ x : J → Bit, ∀ i ∈ T, word A (pack m x) i = false := by
  by_cases e : m = 0
  · refine ⟨0,fun i _ => ?_⟩
    have eq : pack (0:Bit) (0 : J → Bit) = 0 := by funext j; cases j <;> rfl
    rw [e,eq,word,map_zero,Pi.zero_apply,toBool_zero]
  have no : ∀ S ⊆ T, ¬ Witness (linear (fun i j => A i (some j))) (fun i => A i none) S := by
    intro S hS witness
    exact e (small ((witness_cost A h witness).trans_le
      (Nat.mul_le_mul_left _ (card_le_card hS))))
  obtain ⟨x,hx⟩ := (avoid_iff _ _ _).mpr no
  refine ⟨x,fun i hi => ?_⟩
  have eq := hx i hi
  rw [linear_apply] at eq
  rw [word_apply,bit_one _ e]
  change toBool (A i none * 1 + ∑ j, A i (some j) * x j) = false
  rw [eq,mul_one,bit_dbl,toBool_zero]

variable [Fintype B] [DecidableEq B]

def slice (T : Finset (B × I)) (b : B) := univ.filter fun i => (b,i) ∈ T

def heavy (T : Finset (B × I)) := univ.filter fun b => Fintype.card I < 16 * (slice T b).card

theorem slices (T : Finset (B × I)) : ∑ b, (slice T b).card = T.card := by
  have eq : univ.filter (fun p => p ∈ T) = T := by ext; simp
  rw [← congrArg Finset.card eq,card_filter,Fintype.sum_prod_type]
  simp only [slice,card_filter]

theorem heavy_cost (T : Finset (B × I)) :
    Fintype.card I * (heavy T).card ≤ 16 * T.card := by
  calc
    _ = ∑ _ ∈ heavy T, Fintype.card I := by simp [Nat.mul_comm]
    _ ≤ ∑ b ∈ heavy T, 16 * (slice T b).card :=
      sum_le_sum fun _ hb => (mem_filter.mp hb).2.le
    _ ≤ ∑ b, 16 * (slice T b).card :=
      sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [← mul_sum,slices]

theorem offset_family (h : Good A) (T : Finset (B × I)) (m : B → Bit)
    (hz : ∀ b ∈ heavy T, m b = 0) :
    ∃ x : B → J → Bit, ∀ p ∈ T, word A (pack (m p.1) (x p.1)) p.2 = false := by
  choose x hx using fun b => erase_offset A h (slice T b) (m b)
    (fun e => hz b (mem_filter.mpr ⟨mem_univ _,e⟩))
  exact ⟨x,fun p hp => hx p.1 p.2 (mem_filter.mpr ⟨mem_univ _,hp⟩)⟩

end ArrowTime.Code
