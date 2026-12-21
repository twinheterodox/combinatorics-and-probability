module

public import DiceCrossing.Color
public import DiceCrossing.Plates

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls PowerSeries
variable {A B : Die}

namespace Deal
variable (d : Deal A B)

def lineAt (n : ℕ) := record (d.tags (n+(base A+base B)))

theorem unit_tags {k : ℤ} (h : 0 ∈ d.tags k) : d.tags k = [0] := by
  obtain ⟨⟨i,j⟩,m,t⟩ := Cross.mem_types.mp h
  obtain ⟨hi,hj,_⟩ := mem_pairs.mp m
  have c : 3*d.t.kind i + d.s.kind j = 0 := t
  have p : A.weight i = 1 := (d.t.kind_eq hi 0 (by decide)).mp (by omega)
  have q : B.weight j = 1 := (d.s.kind_eq hj 0 (by decide)).mp (by omega)
  have e := d.h.unique m (fun l => (d.h.fraction l).2.ne p)
    (fun l => (d.h.swap.fraction l).2.ne q)
  simp [tags,e,Cross.types,t]

def price (x : ℕ) := d.t.val (x/3) * d.s.val (x%3)

theorem price_tags {k : ℤ} (h : (pairs A B k).Nonempty) :
    ((d.tags k).map d.price).sum = 1 := by
  rw [tags,Cross.sum_types,←d.h.normalized h]
  apply sum_congr rfl
  rintro ⟨i,j⟩ m
  obtain ⟨hi,hj,_⟩ := mem_pairs.mp m
  have := d.s.kind_lt j
  change d.t.val ((3*d.t.kind i + d.s.kind j)/3) *
    d.s.val ((3*d.t.kind i + d.s.kind j)%3) = A.weight i * B.weight j
  rw [show (3*d.t.kind i+d.s.kind j)/3=d.t.kind i by omega,
    show (3*d.t.kind i+d.s.kind j)%3=d.s.kind j by omega,d.t.val_kind hi,d.s.val_kind hj]

theorem price_code (w : Row) :
    (w.code.map d.price).sum = w.mass d.t.a d.t.u d.s.u := by
  have b : d.s.a=1-d.t.a := by linarith [d.sum]
  norm_num [Row.code,Row.raw,List.sum_replicate,price,Hand.val,Row.mass,b]
  ring

def few (A B : Die) := ∀ k, (pairs A B k).card ≤ 4

theorem actual (four : few A B) {k : ℤ} (h : (pairs A B k).Nonempty)
    (hn : 0 ∉ d.tags k) : (record (d.tags k)).Valid d.t.a d.t.u d.s.u := by
  have he : d.tags k = (record (d.tags k)).code := row_code d.colors hn
  refine Row.valid _ d.t.small d.t.other.1 d.s.other.1 ?_ ?_
  · rw [← Row.length,← Row.code,← he,tags,(Cross.types_perm ..).length_eq]
    simpa using four k
  rw [←d.price_code,←he,d.price_tags h]

theorem listed (four : few A B) {p : Plate} (h : p.At d.t.a d.t.u d.s.u) :
    Cross.Listed d.colors (codes p.active) := by
  intro k hk
  change d.tags k ∈ _
  by_cases e : 0 ∈ d.tags k
  · rw [d.unit_tags e]; exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨_,p.contains h (d.actual four hk e),(row_code d.colors e).symm⟩)

end Deal
end DiceCrossing
