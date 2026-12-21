module

public import DiceCrossing.LetacReal.Adjacent
public import DiceCrossing.LetacReal.Count

@[expose] public section
noncomputable section
namespace Letac
open Finset
namespace Adjacent
variable {S T : Finset ℤ}
def plus (p : ℤ × ℤ) := p.1+p.2
def minus (p : ℤ × ℤ) := p.1-p.2

/-- Cross the current and immediately preceding pair of a sum. If a
difference pair intervened, reflection within its progression would
give an intervening sum pair. -/
theorem match_pair (h : regularFibers S T) (p : ℤ × ℤ) (hp : p ∈ S ×ˢ T)
    (latep : late (S ×ˢ T) plus p) :
    ∃ q ∈ S ×ˢ T, plus q = plus p ∧ q.1 < p.1 ∧
    ∀ y ∈ S, y-(p.1-q.2) ∈ T → y < p.1 → y ≤ q.1 := by
  let E := (S ×ˢ T).filter (fun q ↦ plus q=plus p ∧ q.1<p.1)
  obtain ⟨a,ha,he⟩ := latep
  obtain ⟨q,hq,hm⟩ := E.exists_max_image Prod.fst ⟨a,mem_filter.mpr ⟨ha,he⟩⟩
  obtain ⟨hq,eq,lt⟩ := mem_filter.mp hq
  refine ⟨q,hq,eq,lt,?_⟩
  intro y hy ty hly
  by_contra! qy
  obtain ⟨u,v⟩ := mem_product.mp hq
  obtain ⟨i,j⟩ := mem_product.mp hp
  unfold plus at eq
  have hs := between h u hy i (by rwa [show q.1-(p.1-q.2)=p.2 by omega]) ty
    (by rwa [show p.1-(p.1-q.2)=q.2 by omega]) qy hly
  have hm' := hm (q.1+p.1-y,y-(p.1-q.2))
    (mem_filter.mpr ⟨mem_product.mpr ⟨hs,ty⟩,by simp only [plus];omega⟩)
  dsimp only at hm'
  omega

theorem bound (h : regularFibers S T) :
    ((S ×ˢ T).image minus).card ≤ ((S ×ˢ T).image plus).card := by
  classical
  let X := S ×ˢ T
  have left := count X plus (by rintro ⟨a,b⟩ ⟨c,d⟩;simp only [plus,Prod.mk.injEq];omega)
  have right := count X minus (by rintro ⟨a,b⟩ ⟨c,d⟩;simp only [minus,Prod.mk.injEq];omega)
  let L := X.filter (late X plus)
  let R := X.filter (late X minus)
  have get (p) (hp : p ∈ L) := match_pair h p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  choose! q edge using get
  have le : L.card ≤ R.card := by
    apply card_le_card_of_injOn (fun p ↦ (p.1,(q p).2))
    · intro p hp
      obtain ⟨hq,eq,lt,_⟩ := edge p hp
      obtain ⟨u,v⟩ := mem_product.mp hq
      obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp hp).1
      unfold plus at eq
      exact mem_filter.mpr ⟨mem_product.mpr ⟨i,v⟩,((q p).1,p.2),mem_product.mpr ⟨u,j⟩,
        by simp only [minus];omega,lt⟩
    · intro p hp r hr same
      obtain ⟨ip,eq⟩ := Prod.mk.inj same
      obtain ⟨hq,ep,lp,mp⟩ := edge p hp
      obtain ⟨hs,er,lr,mr⟩ := edge r hr
      unfold plus at ep er
      have l := mp (q r).1 (mem_product.mp hs).1
        (by rw [show (q r).1-(p.1-(q p).2)=r.2 by omega];exact (mem_product.mp (mem_filter.mp hr).1).2)
        (by omega)
      have u := mr (q p).1 (mem_product.mp hq).1
        (by rw [show (q p).1-(r.1-(q r).2)=p.2 by omega];exact (mem_product.mp (mem_filter.mp hp).1).2)
        (by omega)
      exact Prod.ext ip (by omega)
  change (X.image minus).card ≤ (X.image plus).card
  unfold L R at le
  omega

end Adjacent

theorem uniform.progressions {A B : Die} (h : uniform A B)
    (ht : regularFibers A.labels B.labels) : A.fair ∧ B.fair := by
  have le : (diffs A B).card ≤ (sums A B).card := Adjacent.bound ht
  by_contra! hn
  exact le.not_gt (h.count (by tauto))
end Letac
