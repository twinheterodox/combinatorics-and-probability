module
public import ArrowTime.ChainError
@[expose] public section

/-! Pack consecutive pairs of full-width tiles. The leftmost site of
each pair carries its private fields and its incoming interface bit. -/

noncomputable section
namespace ArrowTime.Chain
variable {w L q n r : ℕ}

def col (b : ℕ) (c : Bool) (i : Fin n) : ℕ :=
  2*n*b + (if c then n else 0) + i.val

theorem interval {b : ℕ} (c : Bool) (i : Fin n) :
    2*n*b ≤ col b c i ∧ col b c i < 2*n*(b+1) := by
  rw [Nat.mul_add,Nat.mul_one]
  cases c <;> simp only [col,Bool.false_eq_true,↓reduceIte] <;> omega

theorem col_inj {b d : ℕ} {c e : Bool} {i j : Fin n} (h : col b c i = col d e j) :
    b = d ∧ c = e ∧ i = j := by
  have hb := interval (b := b) c i
  have hd := interval (b := d) e j
  have hbd : b = d := by
    rcases lt_trichotomy b d with lt | eq | gt
    · exact False.elim (((hb.2.trans_le (Nat.mul_le_mul_left (2*n) lt)).trans_le hd.1).ne h)
    · exact eq
    · exact False.elim (((hd.2.trans_le (Nat.mul_le_mul_left (2*n) gt)).trans_le hb.1).ne h.symm)
  subst d
  refine ⟨rfl,?_⟩
  cases c <;> cases e <;> simp [col] at h ⊢ <;> omega

def grid (w : ℕ) (fit : 2*n*q ≤ L) : Placement w L (Fin q × Fin w × Fin n) where
  site :=
    { toFun := fun x => (x.2.2.1,⟨col x.2.1.val x.1 x.2.2.2,
        (interval x.1 x.2.2.2).2.trans_le
          ((Nat.mul_le_mul_left (2*n) x.2.1.isLt).trans fit)⟩)
      inj' := by
        rintro ⟨c,b,y,i⟩ ⟨e,d,z,j⟩ h
        obtain ⟨hy,hi⟩ := Prod.mk.inj h
        obtain ⟨hb,hc,hj⟩ := col_inj (congrArg Fin.val hi)
        exact Prod.ext hc (Prod.ext (Fin.ext hb) (Prod.ext hy hj)) }

def centers (hw : 0 < w) (hn : 0 < n) (fit : 2*n*q ≤ L) : Fin q ↪ Site w L :=
  ⟨fun b => (grid w fit).layer false (b,⟨0,hw⟩,⟨0,hn⟩),
    fun _ _ h => (Prod.mk.inj (((grid w fit).layer false).injective h)).1⟩

theorem adjacent (fit : 2*n*q ≤ L) (wide : w ≤ r) (reach : 4*n ≤ r)
    (b d : Fin q) (h : b.val ≤ d.val) (g : d.val ≤ b.val+1)
    (c e : Bool) (i j : Fin w × Fin n) :
    (grid w fit).layer e (d,j) ∈ neighborhood r ((grid w fit).layer c (b,i)) := by
  have lo := Nat.mul_le_mul_left (2*n) h
  have hi := Nat.mul_le_mul_left (2*n) g
  have h₁ := interval (b := b.val) c i.2
  have h₂ := interval (b := d.val) e j.2
  rw [Nat.mul_add,Nat.mul_one] at hi h₁ h₂
  simp only [neighborhood,band,Finset.mem_filter,Finset.mem_univ,true_and]
  change (col d.val e j.2 ≤ col b.val c i.2 + r ∧ col b.val c i.2 ≤ col d.val e j.2 + r)
    ∧ j.1.val ≤ i.1.val + r ∧ i.1.val ≤ j.1.val + r
  omega

theorem local_grid (hw : 0 < w) (hn : 0 < n) (fit : 2*n*q ≤ L)
    (wide : w ≤ r) (reach : 4*n ≤ r) :
    Code.LocalInputs (centers hw hn fit) (link (centers hw hn fit)) (grid w fit) r := by
  intro c b i
  have self : centers hw hn fit b ∈ neighborhood r ((grid w fit).layer c (b,i)) :=
    adjacent fit wide reach b b le_rfl (Nat.le_succ _) c false i _
  refine ⟨self,?_⟩
  intro x y E
  have eq (l : ℕ) (lo : b.val ≤ l) (hi : l ≤ b.val+1) :
      state (centers hw hn fit) c x l = state (centers hw hn fit) c y l := by
    unfold state
    split
    next hl =>
      have mem : centers hw hn fit ⟨l,hl⟩ ∈ neighborhood r ((grid w fit).layer c (b,i)) :=
        adjacent fit wide reach b ⟨l,hl⟩ lo hi c false i _
      rw [E _ mem]
    rfl
  rw [link,link,eq _ (Nat.le_succ _) le_rfl,eq _ le_rfl (Nat.le_succ _)]

end ArrowTime.Chain
