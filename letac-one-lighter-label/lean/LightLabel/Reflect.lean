module

public import LightLabel.Normalize

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

def flip : Table where
  U := D.U.image (fun u ↦ D.m-u)
  m := D.m
  t := D.m-D.t
  a := D.a
  S := D.S.image (fun v ↦ D.n-v)
  b := fun i ↦ D.b (D.n-i)
  zero := mem_image.mpr ⟨_,D.last,sub_self _⟩
  first := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact sub_nonneg.mpr (D.upper v hv)
  last := mem_image.mpr ⟨_,D.zero,sub_zero _⟩
  upper := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact sub_le_self _ (D.first _ hv)
  n := D.n
  stop := by rw [sub_self,D.start]
  beyond := fun i hi ↦ D.neg _ (by omega)
  integral := D.integral
  light := by
    obtain ⟨hp,hm,ht⟩ := D.light
    refine ⟨by omega,by omega,?_⟩
    intro hu
    obtain ⟨v,hv,he⟩ := mem_image.mp hu
    exact ht (by rwa [show D.t=v by omega])
  wt := D.wt
  bounds := fun i ↦ D.bounds _
  support := by
    intro i
    rw [← D.support]
    constructor
    · intro h
      obtain ⟨v,hv,he⟩ := mem_image.mp h
      rwa [show D.n-i=v by omega]
    · intro h
      exact mem_image.mpr ⟨_,h,by omega⟩
  start := by rw [sub_zero,D.stop]
  neg := fun i hi ↦ D.beyond _ (by omega)
  binary := by
    intro i
    have eq : total (D.U.image (fun u ↦ D.m-u)) (D.m-D.t) D.a (fun j ↦ D.b (D.n-j)) i =
        total D.U D.t D.a D.b (D.m+D.n-i) := by
      unfold total
      rw [sum_image (by intro u _ v _ e; dsimp at e; omega)]
      dsimp only
      rw [show D.n-(i-(D.m-D.t)) = D.m+D.n-i-D.t by omega]
      congr 1
      refine sum_congr rfl fun u _ ↦ ?_
      rw [show D.n-(i-(D.m-u)) = D.m+D.n-i-u by omega]
    rw [eq]
    exact D.binary _

theorem flipped (i : ℤ) : i ∈ D.flip.U ↔ D.m-i ∈ D.U := by
  constructor
  · intro h
    obtain ⟨v,hv,he⟩ := mem_image.mp h
    rwa [show D.m-i=v by omega]
  · intro h
    exact mem_image.mpr ⟨_,h,by omega⟩

theorem symmetric_flip : D.flip.symmetric ↔ D.symmetric := by
  unfold symmetric
  simp only [D.flipped,show D.flip.m = D.m from rfl,sub_sub_cancel]
  constructor
  · intro h i hi
    apply h (D.m-i)
    rwa [sub_sub_cancel]
  · intro h i hi
    simpa using h _ hi

theorem orient (hc : ∀ T : Table, T.t < T.m-T.t → T.symmetric) : D.symmetric := by
  rcases D.offCenter.lt_or_gt with h|h
  · exact hc D h
  · exact D.symmetric_flip.mp (hc D.flip (show D.m-D.t < D.m-(D.m-D.t) by omega))

end Table

end LightLabel
