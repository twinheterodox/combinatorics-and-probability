module
public import ArrowTime.Ladder
@[expose] public section

/-! After normalization by the number of leaf cells along one side,
the extra space at a level is summable. The corresponding loss of
privacy is bounded by the same geometric series. -/
noncomputable section
namespace ArrowTime.Ladder
open Layout

def allowance : ℕ := 2^160
def multiplier : ℕ := 5*allowance

theorem border_le {x n l u : ℕ} (hx : 1 ≤ x) (hn : n ≤ 2^33*x) (hl : l ≤ 256*x) :
    border (n*n*l) ((2*(2048*n)+2)*l) u ≤ 2^76*x^3*u := by
  have h1 : 2*(2048*n)+2 ≤ 2^46*x := by omega
  have h2 : x ≤ x^3 := Nat.le_self_pow (by decide) _
  have h3 : x^2 ≤ x^3 := Nat.pow_le_pow_right hx (by decide)
  calc
    _ = (32 + 2*(n*n*l) + (2*(2048*n)+2)*l)*u := by unfold border; ring
    _ ≤ (32 + 2*(2^33*x*(2^33*x)*(256*x)) + (2^46*x)*(256*x))*u := by
      gcongr
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      ring_nf
      omega

theorem extra {H j h u : ℕ}
    (hu : u ≤ 2^44 * weight H (h+1) * thick H j (h+1)) (s : ℕ) :
    let n := splitN H j h
    let z := nextSize n (2048*n) (bits H h) s u
    z * weight H (h+1) ≤ n*s * weight H (h+1) + allowance * scale H j (h+1) := by
  let x := weight H (h+1)
  let n := splitN H j h
  let g := border (n*n*bits H h) ((2*(2048*n)+2)*bits H h) u
  have hx : 1 ≤ x := Nat.one_le_pow _ _ (by decide)
  have hn : n ≤ 2^33*x := (branch H j h).2
  have hs : n+1 ≤ 2^34*x := by omega
  have hg : g ≤ 2^76*x^3*u := border_le hx hn (bits_le _ _)
  have eq : nextSize n (2048*n) (bits H h) s u = n*s+(n+1)*g := by
    change n*(g+s)+g = _
    ring
  dsimp only
  rw [eq,add_mul]
  apply Nat.add_le_add_left
  calc
    (n+1)*g*x ≤ (2^34*x)*(2^76*x^3*(2^44*x*thick H j (h+1)))*x := by gcongr; exact hg.trans (Nat.mul_le_mul_left _ hu)
    _ = 2^154 * (thick H j (h+1) * x^6) := by ring
    _ ≤ allowance * (thick H j (h+1) * x^10) :=
      Nat.mul_le_mul (by unfold allowance; decide)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by decide)))
    _ = _ := by rw [show thick H j (h+1) * x^10 = _ from factor H j (h+1)]

theorem loss {x n : ℕ} (hx : 1 ≤ x) (hn : 2^32*x ≤ n) :
    let d := n*n + 1 - (2*(2048*n)+2)
    d ≤ n*n ∧ 16*x*(n*n) ≤ 16*x*d + n*n := by
  let d := n*n + 1 - (2*(2048*n)+2)
  have sub : n*n ≤ d + 4097*n := by unfold d; omega
  have small : 16*x*4097 ≤ n := by omega
  refine ⟨by omega,?_⟩
  calc
    _ ≤ 16*x*(d+4097*n) := Nat.mul_le_mul_left _ sub
    _ = 16*x*d+16*x*4097*n := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ small) _

end ArrowTime.Ladder
