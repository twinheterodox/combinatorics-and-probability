module

public import DiceCrossing.Tracks
public import DiceCrossing.Conditions

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial
variable {A B : Die} {P Q F J : ℚ[X]} {f g n m i j k : ℕ}

namespace Deal
variable (d : Deal A B)

theorem i_zero (h : n < d.t.f) :
    (d.lineAt n).i = 0 := by
  have e := (d.read_i n).trans ((d.t.mid.mul d.s.top).zero (by have := d.ef; omega))
  exact_mod_cast e

theorem i_one (h : n = d.t.f) :
    (d.lineAt n).i = 1 := by
  have e := (d.read_i n).trans ((d.t.mid.mul d.s.top).one (by have := d.ef; omega))
  exact_mod_cast e

theorem j_zero (h : n < d.t.f) :
    (d.lineAt n).j = 0 := by
  have e := (d.read_j n).trans ((d.t.top.mul d.s.mid).zero (by have := d.ef; omega))
  exact_mod_cast e

theorem j_one (h : n = d.t.f) :
    (d.lineAt n).j = 1 := by
  have e := (d.read_j n).trans ((d.t.top.mul d.s.mid).one (by have := d.ef; omega))
  exact_mod_cast e

theorem r_zero (h : n < d.t.p) :
    (d.lineAt n).r = 0 := by
  have e := (d.read_r n).trans ((d.t.bot.mul d.s.top).zero (by have := d.ef; omega))
  exact_mod_cast e

theorem r_one (h : n = d.t.p) :
    (d.lineAt n).r = 1 := by
  have e := (d.read_r n).trans ((d.t.bot.mul d.s.top).one (by have := d.ef; omega))
  exact_mod_cast e

theorem y_zero (h : n < d.s.p) :
    (d.lineAt n).y = 0 := by
  have e := (d.read_y n).trans ((d.t.top.mul d.s.bot).zero (by have := d.ef; omega))
  exact_mod_cast e

theorem y_one (h : n = d.s.p) :
    (d.lineAt n).y = 1 := by
  have e := (d.read_y n).trans ((d.t.top.mul d.s.bot).one (by have := d.ef; omega))
  exact_mod_cast e

theorem k_zero (h : n < d.t.f+d.t.f) :
    (d.lineAt n).k = 0 := by
  have e := (d.read_k n).trans ((d.t.mid.mul d.s.mid).zero (by have := d.ef; omega))
  exact_mod_cast e

theorem k_one (h : n = d.t.f+d.t.f) :
    (d.lineAt n).k = 1 := by
  have e := (d.read_k n).trans ((d.t.mid.mul d.s.mid).one (by have := d.ef; omega))
  exact_mod_cast e

theorem l_zero (h : n < d.t.p+d.t.f) :
    (d.lineAt n).l = 0 := by
  have e := (d.read_l n).trans ((d.t.bot.mul d.s.mid).zero (by have := d.ef; omega))
  exact_mod_cast e

theorem l_one (h : n = d.t.p+d.t.f) :
    (d.lineAt n).l = 1 := by
  have e := (d.read_l n).trans ((d.t.bot.mul d.s.mid).one (by have := d.ef; omega))
  exact_mod_cast e

theorem g_zero (h : n < d.t.f+d.s.p) :
    (d.lineAt n).g = 0 := by
  have e := (d.read_g n).trans ((d.t.mid.mul d.s.bot).zero (by have := d.ef; omega))
  exact_mod_cast e

theorem g_one (h : n = d.t.f+d.s.p) :
    (d.lineAt n).g = 1 := by
  have e := (d.read_g n).trans ((d.t.mid.mul d.s.bot).one (by have := d.ef; omega))
  exact_mod_cast e

theorem z_zero (h : n < d.t.p+d.s.p) :
    (d.lineAt n).z = 0 := by
  have e := (d.read_z n).trans ((d.t.bot.mul d.s.bot).zero (by have := d.ef; omega))
  exact_mod_cast e

theorem z_one (h : n = d.t.p+d.s.p) :
    (d.lineAt n).z = 1 := by
  have e := (d.read_z n).trans ((d.t.bot.mul d.s.bot).one (by have := d.ef; omega))
  exact_mod_cast e

theorem core : (d.lineAt (2*d.t.f)).k=1 ∧ (d.lineAt (2*d.t.f)).l=0 ∧
    (d.lineAt (2*d.t.f)).g=0 ∧ (d.lineAt (2*d.t.f)).z=0 := by
  have := d.times
  exact ⟨d.k_one (by omega),d.l_zero (by omega),d.g_zero (by omega),d.z_zero (by omega)⟩

theorem no_f : (stamp A 1 * stamp B 1).coeff d.t.f = 0 := by
  change cell A B 1 1 d.t.f = 0
  rw [←d.read_units,d.no_unit (by
    intro e; have i := d.i_one (n:=d.t.f) rfl; rw [e] at i; contradiction),Nat.cast_zero]

theorem no_two : (stamp A 1 * stamp B 1).coeff (2*d.t.f) = 0 := by
  change cell A B 1 1 (2*d.t.f) = 0
  rw [←d.read_units,d.no_unit (by
    intro e; have i := d.core.1; rw [e] at i; contradiction),Nat.cast_zero]

include d in
theorem unit_bound (n : ℕ) : (stamp A 1 * stamp B 1).coeff n ≤ 1 := by
  change cell A B 1 1 n ≤ 1
  rw [←d.read_units]
  exact_mod_cast d.binary n

theorem no_sides : (stamp A 1).coeff d.t.f = 0 ∧ (stamp B 1).coeff d.t.f = 0 := by
  have e := endpoints (stamp_base d.t) (stamp_base d.s)
    (binary_stamp A 1) (binary_stamp B 1) d.t.pos
  rw [d.no_f] at e
  constructor <;> linarith [(binary_stamp A 1 d.t.f).bounds.1,(binary_stamp B 1 d.t.f).bounds.1]

theorem product_row : Layout.productRow (d.lineAt (d.t.p+d.s.p)) = true :=
  decide_eq_true (d.z_one rfl)

theorem required {rs : List Row} (h : Cross.Listed d.colors (codes rs)) :
    Layout.basic rs = true := by
  rw [Layout.basic,Bool.and_eq_true]
  refine ⟨List.any_eq_true.mpr ⟨_,d.belongs h ?_,d.product_row⟩,List.all_eq_true.mpr ?_⟩
  · intro e
    have z := d.z_one (n:=d.t.p+d.s.p) rfl
    rw [e] at z
    contradiction
  intro i hi
  obtain ⟨x,hx,y,hy,he⟩ := d.onto i (List.mem_range.mp hi)
  have m : (x,y) ∈ pairs A B (x+y) := mem_pairs.mpr ⟨hx,hy,rfl⟩
  exact List.any_eq_true.mpr ⟨_,h ⟨_,m⟩,List.contains_iff_mem.mpr (Cross.mem_types.mpr ⟨_,m,he⟩)⟩

end Deal
end DiceCrossing
