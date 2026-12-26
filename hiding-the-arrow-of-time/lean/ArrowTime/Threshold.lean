module
public import ArrowTime.Certificates
@[expose] public section

/-! Count all possible choices of the children needed for a failure.
Each child is charged only inside its own region. -/
noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Clusters

variable {P I : Type} [DecidableEq P] [Fintype P] {N : P → Finset P}
    {U : Set P} {σ b c : ℝ} {p q : Finset P → Prop}

theorem Bound.or (hp : Bound N σ U b p) (hq : Bound N σ U c q) (hs : 0 ≤ σ) :
    Bound N σ U (b+c) (fun R => p R ∨ q R) := by
  let f : Bool → Finset P → Prop := fun i => if i then p else q
  let g : Bool → ℝ := fun i => if i then b else c
  have h : ∀ i ∈ univ, Bound N σ U (g i) (f i) := by
    rintro (_|_) _
    · exact hq
    · exact hp
  apply (either hs univ f g h).mono (Set.Subset.refl _)
  · simp [g]
  · intro R hr
    exact hr.elim (fun h => ⟨true,mem_univ _,h⟩) (fun h => ⟨false,mem_univ _,h⟩)

theorem stop (d : P × ℕ) (sub : ↑(zone N d) ⊆ U) :
    Bound N σ U (σ^d.2) (fun R => d.1 ∈ R ∧ d.2 ≤ (reach N R {d.1}).card) := by
  refine ⟨{{d}},?_,fun _ h => ⟨{d},mem_singleton_self _,?_⟩,by simp [price]⟩
  · intro F hf
    rw [mem_singleton.mp hf]
    exact ⟨by simp [Separated], by simpa⟩
  · intro e he
    rwa [mem_singleton.mp he]

theorem stops (hs : 0 ≤ σ) (A : Finset P) (t : ℕ)
    (sub : ∀ i ∈ A, ↑(ball N i t) ⊆ U) :
    Bound N σ U (A.card * σ^t)
      (fun R => ∃ i ∈ A, i ∈ R ∧ t ≤ (reach N R {i}).card) := by
  simpa only [sum_const,nsmul_eq_mul] using
    (either (N := N) (U := U) hs A
      (fun i R => i ∈ R ∧ t ≤ (reach N R {i}).card)
      (fun _ => σ^t) (fun i hi => stop (i,t) (sub i hi)))

variable (V : I → Set P) (e : I → Finset P → Prop)

theorem all_children (hs : 0 ≤ σ) (J : Finset I) (dis : Set.PairwiseDisjoint (↑J) V)
    (h : ∀ i ∈ J, Bound N σ (V i) b (e i)) :
    Bound N σ (⋃ i ∈ J, V i) (b ^ J.card) (fun R => ∀ i ∈ J, e i R) := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨{∅},?_,fun _ _ => ⟨∅,mem_singleton_self _,by simp [Met]⟩,by simp [price]⟩
    simp [Inside,Separated]
  | @insert i J ne ih =>
    have sub : (↑J : Set I) ⊆ ↑(insert i J) := coe_subset.mpr (subset_insert _ _)
    have hi := h i (mem_insert_self _ _)
    have hj := ih (dis.subset sub) (fun k hk => h k (sub hk))
    have hd : Disjoint (V i) (⋃ j ∈ J, V j) := by
      apply Set.disjoint_iUnion_right.mpr
      intro j
      apply Set.disjoint_iUnion_right.mpr
      intro hj'
      exact dis (mem_insert_self _ _) (sub hj') (by rintro rfl; contradiction)
    apply (hi.both hj hd hs).mono
    · simp
    · rw [card_insert_of_notMem ne,pow_succ']
    · intro R hr
      exact ⟨hr _ (mem_insert_self _ _),fun k hk => hr k (sub hk)⟩

theorem threshold (hs : 0 ≤ σ) (hb : 0 ≤ b) (J : Finset I) (k : ℕ)
    (dis : Set.PairwiseDisjoint (↑J) V) (sub : ∀ i ∈ J, V i ⊆ U)
    (h : ∀ i ∈ J, Bound N σ (V i) b (e i)) :
    Bound N σ U (2^J.card * b^k) (fun R => k ≤ (J.filter fun i => e i R).card) := by
  have one (K : Finset I) (hk : K ∈ J.powersetCard k) :
      Bound N σ U (b^k) (fun R => ∀ i ∈ K, e i R) := by
    obtain ⟨le,eq⟩ := mem_powersetCard.mp hk
    exact (all_children V e hs K (dis.subset (coe_subset.mpr le))
      (fun i hi => h i (le hi))).mono (Set.iUnion₂_subset fun i hi => sub i (le hi))
        (by rw [eq]) (fun _ => id)
  apply (either hs _ _ _ one).mono (Set.Subset.refl _)
  · rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have bound : J.powersetCard k ⊆ J.powerset :=
      fun _ hk => mem_powerset.mpr (mem_powersetCard.mp hk).1
    have := card_le_card bound
    rw [card_powerset] at this
    exact_mod_cast this
  · intro R hr
    obtain ⟨K,le,eq⟩ := exists_subset_card_eq hr
    exact ⟨K,mem_powersetCard.mpr ⟨le.trans (filter_subset _ _),eq⟩,
      fun i hi => (mem_filter.mp (le hi)).2⟩

end ArrowTime.Clusters
