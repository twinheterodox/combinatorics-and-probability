module

public import TilingBoxes.Center

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial

theorem lift_level {a b c r p j : ℕ} [Fact p.Prime] (hr : 0 < r)
    (h : r ≤ level a b c (p^j)) : ∃ F G : (ZMod p)[X], Witness a b c r F G := by
  obtain ⟨x,y,z,k,hx,hy,hz,he,hb⟩ := level_fits h hr
  obtain ⟨F,G,hf,hg,hF,hG,df,dg⟩ := center (ZMod p) hx hy hz he
  let d := p^j
  let i := a+b-d*x
  let l := b+c-d*z
  let H : (ZMod p)[X] := X^i * (X-1)^l
  have hn : (X-1 : (ZMod p)[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ZMod p)
  have h0 : H ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hn)
  have hd : H.natDegree = i+l := by
    unfold H
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hn),
      natDegree_pow,natDegree_X,natDegree_pow,natDegree_X_sub_one,mul_one,mul_one]
  change d*k+r+i+(a+c-d*y)+l ≤ a+b+c at hb
  refine ⟨H*F^d,H*G^d,?_,?_,?_,?_,mul_ne_zero h0 (pow_ne_zero _ hf),
    mul_ne_zero h0 (pow_ne_zero _ hg)⟩
  · apply dvd_trans (pow_dvd_pow X (show a+b ≤ i+x*d by unfold i;rw [mul_comm x];omega))
    rw [pow_add,pow_mul]
    exact mul_dvd_mul (dvd_mul_right ..) (pow_dvd_pow_of_dvd hF _)
  · rw [← mul_add,← add_pow_expChar_pow F G p j]
    apply dvd_trans (pow_dvd_pow (X-1) (show b+c ≤ l+z*d by unfold l;rw [mul_comm z];omega))
    rw [pow_add,pow_mul]
    exact mul_dvd_mul (dvd_mul_left ..) (pow_dvd_pow_of_dvd hG _)
  · rw [natDegree_mul h0 (pow_ne_zero _ hf),hd,natDegree_pow]
    have := Nat.mul_le_mul_left d df
    omega
  · rw [natDegree_mul h0 (pow_ne_zero _ hg),hd,natDegree_pow]
    have := Nat.mul_le_mul_left d dg
    rw [mul_add] at this;omega

end TilingBoxes
