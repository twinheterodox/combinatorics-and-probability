module
public import ArrowTime.DrawMask
@[expose] public section

/-! Expand lattice points into rectangles of square tiles, with a
different tile for every lane and each of the two layers. -/
noncomputable section
namespace ArrowTime.Canvas
variable {P : Type} {n w L r t : ℕ} (c : Canvas P n)

def place (x : ℕ) (i : Fin t) := x*t + i.val

theorem place_range (x : ℕ) (i : Fin t) : x*t ≤ place x i ∧ place x i < (x+1)*t := by
  rw [Nat.succ_mul]
  unfold place
  omega

theorem place_inj {x y : ℕ} {i j : Fin t} (eq : place x i = place y j) :
    x = y ∧ i = j := by
  have le {u v : ℕ} {a b : Fin t} (e : place u a = place v b) : u ≤ v := by
    by_contra! h
    exact (place_range v b).2.not_ge ((Nat.mul_le_mul_right _ h).trans
      ((place_range u a).1.trans_eq e))
  have h := Nat.le_antisymm (le eq) (le eq.symm)
  subst y
  exact ⟨rfl,Fin.ext (Nat.add_left_cancel eq)⟩

def layerCol (p : P) (b : Bool) : Fin (2*n) :=
  ⟨2*(c.lane p).val+b.toNat,by have := (c.lane p).isLt; cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega⟩

def column (p : P) (b : Bool) (i : Fin t) :=
  place (place (c.pix p).x (c.layerCol p b)) i

theorem column_range (p : P) (b : Bool) (i : Fin t) :
    (c.pix p).x * (2*n*t) ≤ c.column p b i ∧
    c.column p b i < ((c.pix p).x+1) * (2*n*t) := by
  have h := place_range (c.pix p).x (c.layerCol p b)
  have g := place_range (place (c.pix p).x (c.layerCol p b)) i
  simp only [← Nat.mul_assoc _ (2*n) t]
  exact ⟨(Nat.mul_le_mul_right _ h.1).trans g.1,g.2.trans_le (Nat.mul_le_mul_right _ h.2)⟩

structure Fits (t w L : ℕ) : Prop where
  vert : ∀ p, ((c.pix p).y+1)*t ≤ w
  horiz : ∀ p, ((c.pix p).x+1)*(2*n*t) ≤ L

variable {c}
abbrev Tile (t : ℕ) := Fin t × Fin t

def Fits.grid (h : c.Fits t w L) : Placement w L (P × Tile t) where
  site :=
    { toFun := fun z =>
        (⟨place (c.pix z.2.1).y z.2.2.1,(place_range _ _).2.trans_le (h.vert _)⟩,
         ⟨c.column z.2.1 z.1 z.2.2.2,(c.column_range _ _ _).2.trans_le (h.horiz _)⟩)
      inj' := by
        rintro ⟨b,p,i,j⟩ ⟨d,q,k,l⟩ eq
        obtain ⟨ev,eh⟩ := Prod.mk.inj eq
        obtain ⟨hy,hi⟩ := place_inj (congrArg Fin.val ev)
        obtain ⟨hx',hj⟩ := place_inj (congrArg Fin.val eh)
        obtain ⟨hx,he⟩ := place_inj hx'
        have hval : 2*(c.lane p).val+b.toNat = 2*(c.lane q).val+d.toNat := congrArg Fin.val he
        have layer : b = d ∧ (c.lane p).val = (c.lane q).val := by
          exact (show ∀ (u v : ℕ) (i j : Bool), 2*u+i.toNat = 2*v+j.toNat → i = j ∧ u = v by
            rintro u v (_|_) (_|_) <;> simp <;> omega) _ _ _ _ hval
        have pq := c.unique p q (by
          exact (show ∀ u v : Pixel, u.x = v.x → u.y = v.y → u = v by
            rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl) _ _ hx hy) (Fin.ext layer.2)
        exact Prod.ext layer.1 (Prod.ext pq (Prod.ext hi hj)) }

theorem interval_step {a b u v m : ℕ} (ha : u < (a+1)*m) (hb : b*m ≤ v)
    (close : a ≤ b+2) (size : 3*m ≤ r) : u ≤ v+r := by
  have h := Nat.mul_le_mul_right m (show a+1 ≤ b+3 by omega)
  rw [Nat.add_mul b 3] at h
  omega

theorem Fits.close (h : c.Fits t w L) (size : 3*(2*n*t) ≤ r)
    {p q : P} (near : (c.pix p).Near (c.pix q) 2) (b d : Bool) (i j : Tile t) :
    h.grid.layer d (q,j) ∈ neighborhood r (h.grid.layer b (p,i)) := by
  have wide : 3*t ≤ r := le_trans (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_left t (show 0 < 2*n by have := (c.lane p).isLt; omega))) size
  obtain ⟨x,y,z,u⟩ := near
  simp only [neighborhood,band,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨⟨interval_step (c.column_range q d j.2).2 (c.column_range p b i.2).1 y size,
    interval_step (c.column_range p b i.2).2 (c.column_range q d j.2).1 x size⟩,
    interval_step (place_range _ j.1).2 (place_range _ i.1).1 u wide,
    interval_step (place_range _ i.1).2 (place_range _ j.1).1 z wide⟩

theorem Fits.reach (h : c.Fits t w L) (size : 3*(2*n*t) ≤ r) : h.grid.Reach r :=
  fun b z => h.close size (Pixel.near_self _ _) b (!b) z.2 z.2

end ArrowTime.Canvas
