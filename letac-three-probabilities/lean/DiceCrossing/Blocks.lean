module

public import DiceCrossing.Remainder

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls PowerSeries
variable {A B : Die} {d : Deal A B} {t : Scale d.t} {s : Scale d.s} {n : ℕ}

theorem double_digit {x y a b : ℚ} (hx : digit x) (hy : digit y)
    (ha : digit (x-a)) (hb : digit (y-b)) (he : b=2*a) : a=0 := by
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> linarith

theorem step_regular {f : ℕ} {P : Series} (h : regular f n P)
    (e : ¬ f ∣ n → coeff n P = 0) : regular f (n+1) P := by
  intro i hi hne
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hl|hl
  · exact h _ hl hne
  exact hl.symm ▸ e (hl ▸ hne)

theorem Block.step (b : Block t s n) (c : CubicProbe d.t.a d.s.a) (hn : n < 3*d.t.f) :
    Block t s (n+1) := by
  have ht (he : ¬ d.t.f ∣ n) : coeff n t.G = 0 ∧ coeff n s.G = 0 ∧
      coeff n t.H = 0 ∧ coeff n s.H = 0 := by
    have z : Edge d.t.f n n := ⟨d.t.pos,he,by have := d.t.pos; omega,.inl rfl⟩
    obtain ⟨eg,eh,es⟩ := b.slopes z c
    have g (j : ℕ) : digit (coeff j (t.G*ink A 1)) := by rw [t.readG]; exact ink_digit ..
    have h (j : ℕ) : digit (coeff j (t.H*ink A 1)) := by rw [t.readH]; exact ink_digit ..
    have p := d.first_order c
    have eq := double_digit (g n) (h n) (t.remainder b.tg b.th p hn b.tg g)
      (t.remainder b.tg b.th p hn b.th h) eh
    rw [eq] at eg eh
    rw [eg] at es
    exact ⟨eq,eg,by linarith,by rcases es with e|e <;> linarith⟩
  exact ⟨step_regular b.tg (fun e => (ht e).1),step_regular b.sg (fun e => (ht e).2.1),
    step_regular b.th (fun e => (ht e).2.2.1),step_regular b.sh (fun e => (ht e).2.2.2)⟩

theorem blocks (t : Scale d.t) (s : Scale d.s) (c : CubicProbe d.t.a d.s.a) :
    Block t s (3*d.t.f) := by
  suffices h : ∀ m ≤ 3*d.t.f, Block t s m from h _ le_rfl
  intro m
  induction m with
  | zero => intro _; constructor <;> intro _ hl; all_goals omega
  | succ i ih => exact fun h => (ih (by omega)).step c (by omega)

theorem Block.linear (b : Block t s (3*d.t.f)) (c : CubicProbe d.t.a d.s.a) :
    regular d.t.f (4*d.t.f) (t.H-C 2*t.G) ∧
    (regular d.t.f (4*d.t.f) (s.H-C 2*s.G) ∨ regular d.t.f (4*d.t.f) (s.H-C 3*s.G)) := by
  have edge (i : ℕ) (hi : i < 4*d.t.f) (he : ¬ d.t.f ∣ i) :
      Edge d.t.f (3*d.t.f) i := ⟨d.t.pos,he,by omega,.inr (by omega)⟩
  constructor
  · intro i hi he
    rw [map_sub,coeff_C_mul,(b.slopes (edge i hi he) c).2.1,sub_self]
  rcases (d.orders c).2 with hp|hp
  · left
    intro i hi he
    have z := edge i hi he
    rw [map_sub,coeff_C_mul,←b.together z c hp,b.joint z c hp,b.first z c,sub_self]
  right
  intro i hi he
  have z := edge i hi he
  rw [map_sub,coeff_C_mul,(b.delayed z c hp).2,b.first z c,sub_self]

end DiceCrossing
