module

public import DiceCrossing.LetacValues.Spread
public import DiceCrossing.LetacValues.Steps
public import DiceCrossing.Letac.Forced

@[expose] public section
noncomputable section
namespace Letac
open Finset Counts
variable {A B : Die} {x y z d : ℤ}

/-- Steps from the unique lighter label to a unit. -/
def steps (A : Die) (x : ℤ) := A.units.image fun u ↦ u-x

def incoming (A B : Die) (x z : ℤ) :=
  B.light.filter fun y ↦ x+z-y ∈ A.units

theorem mem_incoming : y ∈ incoming A B x z ↔ y ∈ B.light ∧ z-y ∈ steps A x := by
  rw [incoming,mem_filter,steps,mem_image]
  constructor
  · rintro ⟨hy,hu⟩
    exact ⟨hy,_,hu,by omega⟩
  · rintro ⟨hy,u,hu,he⟩
    exact ⟨hy,by rwa [show x+z-y=u by omega]⟩

theorem uniform.incoming_total (h : uniform A B) (hx : A.light = {x}) (z : ℤ) :
    row A B (x+z) = A.weight x * B.coeff z +
      ∑ y ∈ incoming A B x z, B.weight y := by
  rw [h.expand,hx,sum_singleton,add_sub_cancel_left,incoming,sum_filter]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [Die.indicator,Die.units,mem_sdiff,ite_mul,one_mul,zero_mul]

theorem uniform.incoming_one (h : uniform A B) (hx : A.light = {x}) (hz : z ∈ B.light) :
    A.weight x * B.weight z + ∑ y ∈ incoming A B x z, B.weight y = 1 := by
  have hl : x ∈ A.light := by simp [hx]
  have hn : (mixed A B (x+z)).Nonempty :=
    ⟨(x,z),mem_filter.mpr ⟨mem_pairs.mpr ⟨light_sub A hl,light_sub B hz,rfl⟩,Or.inl hl⟩⟩
  rw [← Die.coeff_light hz,← h.incoming_total hx,h.row_one hn]

theorem uniform.no_cycle (h : uniform A B) (hx : A.light = {x}) (hb : B.light.Nonempty)
    {Y : Finset ℤ} (hY : Y ⊆ B.light) (hy : B.light.min' hb ∈ Y)
    (cl : Steps.closed (steps A x) Y) (pre : ∀ z ∈ Y, ∃ j ∈ incoming A B x z, j ∈ Y) :
    False := by
  let y := B.light.min' hb
  let l := A.labels.min' A.nonempty
  let m := B.labels.min' B.nonempty
  have hA : A.light.Nonempty := hx.symm ▸ singleton_nonempty _
  have he : x-l=y-m := by
    have e := h.first_light hA hb
    rwa [show A.light.min' hA = x from mem_singleton.mp (hx ▸ min'_mem _ hA)] at e
  have pred (z) (hz : z ∈ Y) : ∃ d ∈ steps A x, z-d ∈ Y := by
    obtain ⟨j,hj,ht⟩ := pre z hz
    exact ⟨z-j,(mem_incoming.mp hj).2,by rwa [show z-(z-j)=j by omega]⟩
  obtain ⟨d,hd,hz⟩ := Steps.successor cl pred hy
  obtain ⟨u,hu,hdu⟩ := mem_image.mp hd
  obtain ⟨hul,hum⟩ := mem_sdiff.mp hu
  have hu' : (u,m) ∈ pairs A B (u+m) := mem_pairs.mpr ⟨hul,min'_mem ..,rfl⟩
  have h₀ : m ∉ B.light := (h.maximal (least A B)).2
  have hc := h.unique hu' hum h₀
  change y+d ∈ Y at hz
  have ht : (l,y+d) ∈ pairs A B (u+m) :=
    mem_pairs.mpr ⟨min'_mem ..,light_sub B (hY hz),by omega⟩
  rw [hc,mem_singleton,Prod.mk.injEq] at ht
  exact h₀ (ht.2 ▸ hY hz)

end Letac
