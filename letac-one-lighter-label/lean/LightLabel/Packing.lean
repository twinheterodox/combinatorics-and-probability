module

public import LightLabel.Nonnegative

@[expose] public section
noncomputable section
namespace LightLabel
open Finset
open scoped Classical

namespace Table
variable (D : Table)

theorem pack (S : Finset ℤ) (hs : S ⊆ D.U) {lo hi : ℤ} (hl : lo ≤ hi+D.r)
    (h : ∀ u ∈ S, lo ≤ u ∧ u ≤ hi) :
    (S.card:ℤ)*D.r ≤ hi+D.r-lo := by
  induction S using Finset.strongInductionOn generalizing hi with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS|hS
    · rw [hS,card_empty,Nat.cast_zero,zero_mul];omega
    let x := S.max' hS
    have hx : x ∈ S := max'_mem ..
    have hx' := h x hx
    have hh := ih (S.erase x) (erase_ssubset hx) (Subset.trans (erase_subset ..) hs)
      (hi:=x-D.r) (by omega) (by
        intro u hu
        obtain ⟨hn,hm⟩ := mem_erase.mp hu
        have ha := D.apart (hs hm) (hs hx) (lt_of_le_of_ne (le_max' _ u hm) hn)
        exact ⟨(h u hm).1,by omega⟩)
    rw [card_erase_of_mem hx,Nat.cast_sub (card_pos.mpr hS),Nat.cast_one,sub_mul,one_mul] at hh
    omega

theorem span : (D.U.card:ℤ)*D.r ≤ D.m+D.r := by
  have hm := D.three_r
  have hr := D.r_pos
  simpa using D.pack D.U (Subset.refl _) (lo:=0) (hi:=D.m) (by omega)
    fun u hu ↦ ⟨D.first _ hu,D.upper _ hu⟩

theorem width_four (hm : D.m < 4*D.r) {u : ℤ} (hu : u ∈ D.U) (hn : u ≠ 0)
    (hn' : u ≠ D.r) : u = D.m-D.r ∨ u = D.m := by
  have := D.next_two hu hn hn'
  have := D.upper _ hu
  by_cases he : u = D.m
  · exact .inr he
  by_cases he' : u = D.m-D.r
  · exact .inl he'
  have := D.next_two (D.symmetry _ hu) (by omega) (by omega)
  omega

def index (h : ℕ) := (h:ℤ)*D.t+D.r
def offset (h : ℕ) := D.index h-D.delta
def change (h : ℕ) (u : ℤ) := D.Z (D.t+(D.index h-u))
def rises (h : ℕ) := D.U.filter fun u ↦ 0 < D.change h u
def falls (h : ℕ) := D.U.filter fun u ↦ D.change h u < 0

theorem change_sum (ht : D.t < D.s) {h : ℕ} (hb : D.Break h) :
    D.jump (h-1)*(D.J.coeff (D.r-↑(h+1)*D.delta)+(h:ℤ)-1) =
      1-D.J.coeff (D.offset h)+(∑ u ∈ D.U, D.change h u) := by
  have he := (D.readings ht hb).2
  rw [E,D.totals hb D.r_mem,
    show ↑(h+1)*D.t+D.r-D.s=D.offset h by unfold offset index delta;push_cast;ring,
    show ↑(h+1)*D.t+D.r=D.t+D.index h by unfold index;push_cast;ring] at he
  simp only [change,← add_sub_assoc]
  omega

theorem change_range (h : ℕ) (u : ℤ) : -1 ≤ D.change h u ∧ D.change h u ≤ 1 := by
  have := D.J_binary (D.t+(D.index h-u))
  have := D.bit_cases (D.t+(D.index h-u))
  unfold change Z
  omega

theorem count_range (h : ℕ) :
    -((D.falls h).card:ℤ) ≤ ∑ u ∈ D.U, D.change h u ∧
    (∑ u ∈ D.U, D.change h u) ≤ ((D.rises h).card:ℤ) := by
  have hp : ((D.rises h).card:ℤ) = ∑ u ∈ D.U, if 0 < D.change h u then 1 else 0 := by
    rw [← sum_filter,rises];simp
  have hn : -((D.falls h).card:ℤ) = ∑ u ∈ D.U, if D.change h u < 0 then -1 else 0 := by
    rw [← sum_filter,falls];simp
  rw [hp,hn]
  constructor <;> refine sum_le_sum fun u _ ↦ ?_ <;>
    have := D.change_range h u <;> split <;> omega

end Table
end LightLabel
