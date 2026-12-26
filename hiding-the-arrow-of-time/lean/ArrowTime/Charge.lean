module
public import ArrowTime.Reach
public import ArrowTime.ClusterNoise
@[expose] public section

/-! Charge the costs of several separated failures to distinct sites even
when they point to the same component. -/
noncomputable section
open Finset
namespace ArrowTime.Clusters

variable {P : Type} [DecidableEq P] (N : P → Finset P)

def ball (i : P) : ℕ → Finset P
  | 0 => {i}
  | n+1 => halo N (ball i n)

theorem ball_base (i : P) (n : ℕ) : i ∈ ball N i n := by
  induction n with
  | zero => exact mem_singleton_self _
  | succ n ih => exact mem_union_left _ ih

theorem ball_size {i : P} {T : Finset P} (h : Grows N {i} T)
    (n : ℕ) (hn : n ≤ T.card) : n ≤ (T ∩ ball N i n).card := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let S := T ∩ ball N i n
    let U := T ∩ ball N i (n+1)
    have sub : S ⊆ U := by
      intro j hj
      exact mem_inter.mpr ⟨(mem_inter.mp hj).1,mem_union_left _ (mem_inter.mp hj).2⟩
    by_cases e : U ⊆ S
    · have hs : {i} ⊆ S := singleton_subset_iff.mpr
        (mem_inter.mpr ⟨h.1 (mem_singleton_self i),ball_base N i n⟩)
      have ht : T ⊆ S := by
        apply h.2 S hs
        intro j hj k hk ht
        exact e (mem_inter.mpr ⟨ht,mem_union_right _
          (mem_biUnion.mpr ⟨j,(mem_inter.mp hj).2,hk⟩)⟩)
      exact hn.trans (card_le_card (ht.trans sub))
    · exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (card_lt_card ⟨sub,e⟩))

abbrev Demands (P : Type) := Finset (P × ℕ)
def zone (d : P × ℕ) := ball N d.1 d.2
def Separated (F : Demands P) := Set.PairwiseDisjoint (↑F) (zone N)
def price (F : Demands P) := ∑ d ∈ F, d.2
def anchors (F : Demands P) := F.image Prod.fst

variable [Fintype P] (R : Finset P)

def Met (F : Demands P) : Prop :=
  ∀ d ∈ F, d.1 ∈ R ∧ d.2 ≤ (reach N R {d.1}).card

theorem charge (F : Demands P) (sep : Separated N F) (met : Met N R F) :
    price F ≤ (reach N R (anchors F)).card := by
  let T := reach N R (anchors F)
  let b : P × ℕ → Finset P := fun d => T ∩ zone N d
  have dis : Set.PairwiseDisjoint (↑F) b := by
    intro i hi j hj ne
    exact Disjoint.mono inter_subset_right inter_subset_right (sep hi hj ne)
  have sub : anchors F ⊆ R := by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    exact (met d hd).1
  calc
    _ ≤ ∑ d ∈ F, (b d).card := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hr,hp⟩ := met d hd
      have ha : {d.1} ⊆ T := singleton_subset_iff.mpr
        (reach_base N R sub (mem_image_of_mem _ hd))
      have hs := reach_le N R ha (reach_closed N R _)
      exact (ball_size N (reach_grows N R (singleton_subset_iff.mpr hr)) _ hp).trans
        (card_le_card (inter_subset_inter_right hs))
    _ = (F.biUnion b).card := (card_biUnion dis).symm
    _ ≤ _ := card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_left)

theorem charged_witness (E : Finset P)
    (half : ∀ T ⊆ R, Closed N R T → T.card ≤ 2 * (T ∩ E).card)
    (F : Demands P) (sep : Separated N F) (met : Met N R F) :
    Witness N (anchors F) (price F) E := by
  have sub : anchors F ⊆ R := by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    exact (met d hd).1
  exact ⟨_,reach_grows N R sub,charge N R F sep met,
    half _ (reach_sub N R _) (reach_closed N R _)⟩

end ArrowTime.Clusters
