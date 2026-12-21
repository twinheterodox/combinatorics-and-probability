module

public import DiceCrossing.Letac.Collisions

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {S T : Finset ℤ}

def distinctTotals (S T : Finset ℤ) : Prop :=
  Set.InjOn (fun t : ℤ × ℤ ↦ t.1 + t.2) ↑(S ×ˢ T)

def flat (S : Finset ℤ) (hs : S.Nonempty) : Die where
  labels := S
  nonempty := hs
  p _ := 1 / (S.card : ℝ)
  pos _ _ := one_div_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr hs))
  total := by
    rw [sum_const,nsmul_eq_mul,mul_one_div,div_self (Nat.cast_pos.mpr (card_pos.mpr hs)).ne']

theorem Die.fair.value (ha : A.fair) {x : ℤ} (hx : x ∈ A.labels) :
    A.p x = 1 / (A.labels.card : ℝ) := by
  apply (eq_div_iff (Nat.cast_pos.mpr (card_pos.mpr A.nonempty)).ne').mpr
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact (sum_congr rfl (fun y hy ↦ ha _ hx _ hy)).trans A.total

theorem uniform.distinct (h : uniform A B) (ha : A.fair) :
    distinctTotals A.labels B.labels := by
  have hb := h.fair_iff.mp ha
  rw [Die.fair_iff,card_eq_zero] at ha hb
  rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv he
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  have hm : (x,y) ∈ pairs A B (u+v) := mem_pairs.mpr ⟨hx,hy,he⟩
  rw [h.unique (mem_pairs.mpr ⟨hu,hv,rfl⟩) (by simp [ha]) (by simp [hb]),mem_singleton] at hm
  exact hm

theorem distinctTotals.single (hd : distinctTotals A.labels B.labels)
    {x y k : ℤ} (hm : (x,y) ∈ pairs A B k) : pairs A B k = {(x,y)} := by
  ext ⟨u,v⟩
  rw [mem_singleton]
  exact ⟨fun hu ↦ hd (mem_filter.mp hu).1 (mem_filter.mp hm).1
    ((mem_pairs.mp hu).2.2.trans (mem_pairs.mp hm).2.2.symm),fun he ↦ he.symm ▸ hm⟩

theorem distinctTotals.uniform (hd : distinctTotals A.labels B.labels)
    (ha : A.fair) (hb : B.fair) : uniform A B := by
  rintro k l ⟨⟨x,y⟩,hx⟩ ⟨⟨u,v⟩,hu⟩
  rw [singleton_mass (hd.single hx),singleton_mass (hd.single hu),
    ha x (mem_pairs.mp hx).1 u (mem_pairs.mp hu).1,
    hb y (mem_pairs.mp hx).2.1 v (mem_pairs.mp hu).2.1]

theorem Die.small (A : Die) (ha : A.labels.card < 2) : A.fair := by
  intro x hx y hy
  exact congrArg A.p (card_le_one_iff.mp (show A.labels.card ≤ 1 by omega) hx hy)

/-- The main lighter-label implication, kept separate from its support corollary. -/
def seven : Prop := ∀ A B : Die, uniform A B → A.light.card + B.light.card ≤ 7 → A.fair ∧ B.fair

theorem support_unique (hseven : seven) (hs : A.labels.card + B.labels.card ≤ 11)
    (h : uniform A B) : (∀ x ∈ A.labels, A.p x = 1 / (A.labels.card : ℝ)) ∧
      (∀ y ∈ B.labels, B.p y = 1 / (B.labels.card : ℝ)) ∧ distinctTotals A.labels B.labels := by
  have ha : A.fair := by
    rcases lt_or_ge A.labels.card 2 with hA | hA
    · exact A.small hA
    rcases lt_or_ge B.labels.card 2 with hB | hB
    · exact h.fair_iff.mpr (B.small hB)
    exact (hseven A B h (h.light_bound hA hB hs)).1
  exact ⟨fun _ hx ↦ ha.value hx,fun _ hy ↦ (h.fair_iff.mp ha).value hy,h.distinct ha⟩

theorem attainable (hs : S.Nonempty) (ht : T.Nonempty) (hd : distinctTotals S T) :
    ∃ A B : Die, A.labels = S ∧ B.labels = T ∧ uniform A B := by
  refine ⟨flat S hs,flat T ht,rfl,rfl,?_⟩
  exact distinctTotals.uniform (A := flat S hs) (B := flat T ht) hd
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

theorem support_iff (hseven : seven) (hs : S.Nonempty) (ht : T.Nonempty)
    (hc : S.card + T.card ≤ 11) :
    (∃ A B : Die, A.labels = S ∧ B.labels = T ∧ uniform A B) ↔ distinctTotals S T := by
  refine ⟨?_,attainable hs ht⟩
  rintro ⟨A,B,rfl,rfl,h⟩
  exact (support_unique hseven hc h).2.2

end Letac
