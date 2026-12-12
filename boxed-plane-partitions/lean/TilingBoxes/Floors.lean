module

public import TilingBoxes.Lcm

@[expose] public section
namespace TilingBoxes
open Finset
variable {a b c d n : ℕ}

def H (d n : ℕ) := ∑ i ∈ range n, i/d

theorem Hsmall (h : n ≤ d) : H d n = 0 :=
  sum_eq_zero fun _ hi ↦ Nat.div_eq_of_lt ((mem_range.mp hi).trans_le h)

theorem Hstep (hd : 0 < d) (n : ℕ) : H d (n+d) = H d n+n := by
  rw [add_comm n d,H,sum_range_add]
  change H d d+_ = _
  rw [Hsmall le_rfl,zero_add]
  simp [Nat.add_div_left _ hd,sum_add_distrib,H]

theorem Htwo (hd : 0 < d) (h : n ≤ 2*d) : H d n = n-d := by
  by_cases ht : n ≤ d
  · rw [Hsmall ht];omega
  have he := Hstep hd (n-d)
  rw [Nat.sub_add_cancel (by omega),Hsmall (show n-d ≤ d by omega)] at he
  omega

theorem Hthree (hd : 0 < d) (h : n ≤ 3*d) : H d n = (n-d)+(n-2*d) := by
  by_cases ht : n ≤ d
  · rw [Hsmall ht];omega
  have he := Hstep hd (n-d)
  rw [Nat.sub_add_cancel (by omega),Htwo hd (show n-d ≤ 2*d by omega)] at he
  omega

theorem residues (ha : a < d) (hb : b < d) (hc : c < d) :
    H d (a+b+c) + H d a + H d b + H d c =
      level a b c d + H d (a+b) + H d (a+c) + H d (b+c) := by
  have hd : 0 < d := by omega
  rw [Hsmall ha.le,Hsmall hb.le,Hsmall hc.le,Hthree hd (by omega),Htwo hd (by omega),
    Htwo hd (by omega),Htwo hd (by omega)]
  simp only [level,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc]
  simp only [← min_add_add_right,add_zero]
  apply le_antisymm
  · simp only [le_min_iff];omega
  · simp only [min_le_iff];omega

theorem floor_level (hd : 0 < d) (a b c : ℕ) :
    H d (a+b+c) + H d a + H d b + H d c =
      level a b c d + H d (a+b) + H d (a+c) + H d (b+c) := by
  induction a using Nat.strong_induction_on with
  | ind a iha =>
    by_cases ha : a < d
    case neg =>
      obtain ⟨u,rfl⟩ : ∃ u, a = u+d := ⟨a-d,by omega⟩
      rw [show u+d+b+c = u+b+c+d by omega, show u+d+b = u+b+d by omega,
        show u+d+c = u+c+d by omega,Hstep hd,Hstep hd,Hstep hd,Hstep hd,
        show level (u+d) b c d = level u b c d by simp [level]]
      have := iha u (by omega)
      omega
    clear iha
    induction b using Nat.strong_induction_on with
    | ind b ihb =>
      by_cases hb : b < d
      case neg =>
        obtain ⟨u,rfl⟩ : ∃ u, b = u+d := ⟨b-d,by omega⟩
        rw [show a+(u+d)+c = a+u+c+d by omega, show a+(u+d) = a+u+d by omega,
          show u+d+c = u+c+d by omega,Hstep hd,Hstep hd,Hstep hd,Hstep hd,
          show level a (u+d) c d = level a u c d by simp [level]]
        have := ihb u (by omega)
        omega
      clear ihb
      induction c using Nat.strong_induction_on with
      | ind c ihc =>
        by_cases hc : c < d
        · exact residues ha hb hc
        obtain ⟨u,rfl⟩ : ∃ u, c = u+d := ⟨c-d,by omega⟩
        rw [show a+b+(u+d) = a+b+u+d by omega, show a+(u+d) = a+u+d by omega,
          show b+(u+d) = b+u+d by omega,Hstep hd,Hstep hd,Hstep hd,Hstep hd,
          show level a b (u+d) d = level a b u d by simp [level]]
        have := ihc u (by omega)
        omega

end TilingBoxes
