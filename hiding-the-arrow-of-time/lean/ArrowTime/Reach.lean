module
public import ArrowTime.ClusterCount
@[expose] public section

/-! Components obtained by closing a set of starting sites inside a residual
support. Distinct components are disjoint for a symmetric neighborhood. -/

noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Clusters
variable {P : Type} [DecidableEq P] [Fintype P]
  (N : P → Finset P) (R : Finset P)

def Closed (S : Finset P) : Prop := ∀ i ∈ S, ∀ j ∈ N i, j ∈ R → j ∈ S

def reach (A : Finset P) : Finset P :=
  R.filter fun j => ∀ S, A ⊆ S → Closed N R S → j ∈ S

theorem reach_sub (A : Finset P) : reach N R A ⊆ R := filter_subset _ _

theorem reach_base {A : Finset P} (ha : A ⊆ R) : A ⊆ reach N R A :=
  fun _ h => mem_filter.mpr ⟨ha h,fun _ hS _ => hS h⟩

theorem reach_le {A S : Finset P} (h : A ⊆ S) (hc : Closed N R S) :
    reach N R A ⊆ S := fun _ hj => (mem_filter.mp hj).2 S h hc

theorem reach_closed (A : Finset P) : Closed N R (reach N R A) :=
  fun i hi j hj hr => mem_filter.mpr ⟨hr, fun _ h hc =>
    hc i (reach_le N R h hc hi) j hj hr⟩

theorem reach_grows {A : Finset P} (ha : A ⊆ R) : Grows N A (reach N R A) := by
  refine ⟨reach_base N R ha,fun S h hc => ?_⟩
  have sub : A ⊆ S ∩ reach N R A :=
    fun _ hi => mem_inter.mpr ⟨h hi,reach_base N R ha hi⟩
  apply Subset.trans (reach_le N R sub _) inter_subset_left
  intro i hi j hj hr
  obtain ⟨hs,ht⟩ := mem_inter.mp hi
  have e := reach_closed N R A i ht j hj hr
  exact mem_inter.mpr ⟨hc i hs j hj e,e⟩

def Sym (N : P → Finset P) : Prop := ∀ i j, j ∈ N i → i ∈ N j

omit [Fintype P] in
theorem complement_closed (sym : Sym N) {S : Finset P} (hc : Closed N R S) :
    Closed N R (R \ S) := by
  intro i hi j hj hr
  obtain ⟨hi',hn⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨hr,fun h => hn (hc j h i (sym i j hj) hi')⟩

def parts : Finset (Finset P) := R.image fun i => reach N R {i}

theorem part_closed {C : Finset P} (hc : C ∈ parts N R) : Closed N R C := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hc
  exact reach_closed N R _

theorem part_sub {C : Finset P} (hc : C ∈ parts N R) : C ⊆ R := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hc
  exact reach_sub N R _

theorem part_eq (sym : Sym N) {a : P} {C : Finset P} (hc : C ∈ parts N R)
    (ha : a ∈ C) : C = reach N R {a} := by
  refine Subset.antisymm ?_ (reach_le N R (singleton_subset_iff.mpr ha) (part_closed N R hc))
  have hr := part_sub N R hc ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  by_cases e : i ∈ reach N R {a}
  · exact reach_le N R (singleton_subset_iff.mpr e) (reach_closed N R _)
  have eq := reach_le N R (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hi,e⟩))
    (complement_closed N R sym (reach_closed N R _)) ha
  exact False.elim ((mem_sdiff.mp eq).2
    (reach_base N R (singleton_subset_iff.mpr hr) (mem_singleton_self a)))

theorem part_unique (sym : Sym N) {a : P} (ha : a ∈ R) :
    ∃! C, C ∈ parts N R ∧ a ∈ C := by
  refine ⟨reach N R {a},⟨mem_image_of_mem _ ha,?_⟩,
    fun _ h => part_eq N R sym h.1 h.2⟩
  exact reach_base N R (singleton_subset_iff.mpr ha) (mem_singleton_self a)

end ArrowTime.Clusters
