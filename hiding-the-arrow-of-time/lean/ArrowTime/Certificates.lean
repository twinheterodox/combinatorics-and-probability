module
public import ArrowTime.Common
@[expose] public section

/-! An event on the residual support is covered by finitely many possible
sets of demands. Costs multiply on disjoint regions without any independence
assumption. Convert to probability only after combining the demands. -/

noncomputable section
open Finset
open scoped Classical
namespace ArrowTime.Clusters
variable {P I Y : Type} [DecidableEq P] [Fintype P]
  {N : P → Finset P} {U V : Set P} {F G : Demands P}

def Inside (N : P → Finset P) (U : Set P) (F : Demands P) : Prop :=
  Separated N F ∧ ∀ d ∈ F, ↑(zone N d) ⊆ U

def Bound (N : P → Finset P) (σ : ℝ) (U : Set P) (b : ℝ) (p : Finset P → Prop) : Prop :=
  ∃ W : Finset (Demands P), (∀ F ∈ W, Inside N U F) ∧
    (∀ R, p R → ∃ F ∈ W, Met N R F) ∧ (∑ F ∈ W, σ ^ price F) ≤ b

variable {σ b c : ℝ} {p q : Finset P → Prop}

theorem Bound.mono (h : Bound N σ U b p) (sub : U ⊆ V) (le : b ≤ c)
    (imp : ∀ R, q R → p R) : Bound N σ V c q := by
  obtain ⟨W,hw,hp,hb⟩ := h
  exact ⟨W,fun D hd => ⟨(hw D hd).1,fun d h => ((hw D hd).2 d h).trans sub⟩,
    fun R hr => hp R (imp R hr),hb.trans le⟩

omit [Fintype P] in
theorem Inside.disjoint (h : Inside N U F) (g : Inside N V G)
    (dis : Disjoint U V) : Disjoint F G := by
  exact disjoint_left.mpr fun d hd he =>
    Set.disjoint_left.mp dis (h.2 d hd (ball_base N d.1 d.2))
      (g.2 d he (ball_base N d.1 d.2))

omit [Fintype P] in
theorem Inside.union (h : Inside N U F) (g : Inside N V G) (dis : Disjoint U V) :
    Inside N (U ∪ V) (F ∪ G) := by
  constructor
  · intro d hd e he ne
    rcases mem_union.mp hd with hd|hd <;> rcases mem_union.mp he with he|he
    · exact h.1 hd he ne
    · exact disjoint_left.mpr fun _ hu hv =>
        Set.disjoint_left.mp dis (h.2 _ hd hu) (g.2 _ he hv)
    · exact disjoint_left.mpr fun _ hv hu =>
        Set.disjoint_left.mp dis (h.2 _ he hu) (g.2 _ hd hv)
    · exact g.1 hd he ne
  · intro d hd i hi
    rcases mem_union.mp hd with e|e
    · exact Or.inl (h.2 d e hi)
    · exact Or.inr (g.2 d e hi)

theorem Bound.both (h : Bound N σ U b p) (g : Bound N σ V c q) (dis : Disjoint U V)
    (hs : 0 ≤ σ) : Bound N σ (U ∪ V) (b*c) (fun R => p R ∧ q R) := by
  obtain ⟨A,ha,pa,ba⟩ := h
  obtain ⟨B,hb,pb,bb⟩ := g
  let f : Demands P × Demands P → Demands P := fun z => z.1 ∪ z.2
  refine ⟨(A ×ˢ B).image f,?_,?_,?_⟩
  · intro D hd
    obtain ⟨⟨F,G⟩,hz,rfl⟩ := mem_image.mp hd
    obtain ⟨hf,hg⟩ := mem_product.mp hz
    exact (ha F hf).union (hb G hg) dis
  · rintro R ⟨h₁,h₂⟩
    obtain ⟨F,hf,mf⟩ := pa R h₁
    obtain ⟨G,hg,mg⟩ := pb R h₂
    exact ⟨_,mem_image.mpr ⟨(F,G),mem_product.mpr ⟨hf,hg⟩,rfl⟩,
      fun d hd => (mem_union.mp hd).elim (mf d) (mg d)⟩
  · calc
      _ ≤ ∑ z ∈ A ×ˢ B, σ ^ price (f z) :=
        sum_image_le_of_nonneg (g := f) (fun _ _ => by positivity)
      _ = (∑ F ∈ A, σ ^ price F) * (∑ G ∈ B, σ ^ price G) := by
        rw [sum_product,sum_mul]
        refine sum_congr rfl fun F hf => ?_
        rw [mul_sum]
        refine sum_congr rfl fun G hg => ?_
        simp only [f,price,sum_union ((ha F hf).disjoint (hb G hg) dis),pow_add]
      _ ≤ _ := mul_le_mul ba bb (by positivity) (le_trans (by positivity) ba)

theorem either (hs : 0 ≤ σ) (J : Finset I) (e : I → Finset P → Prop) (cost : I → ℝ)
    (h : ∀ i ∈ J, Bound N σ U (cost i) (e i)) :
    Bound N σ U (∑ i ∈ J, cost i) (fun R => ∃ i ∈ J, e i R) := by
  choose! W hw he hb using h
  refine ⟨J.biUnion W,?_,?_,?_⟩
  · intro F hf
    obtain ⟨i,hi,hf⟩ := mem_biUnion.mp hf
    exact hw i hi F hf
  · rintro R ⟨i,hi,hp⟩
    obtain ⟨F,hf,mf⟩ := he i hi R hp
    exact ⟨_,mem_biUnion.mpr ⟨i,hi,hf⟩,mf⟩
  · have eq : J.biUnion W = (J.sigma W).image (fun z => z.2) := by
      ext D
      simp
    rw [eq]
    refine (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
    rw [sum_sigma]
    exact sum_le_sum hb

end ArrowTime.Clusters
