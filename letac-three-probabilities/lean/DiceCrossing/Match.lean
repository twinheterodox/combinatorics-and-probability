module

public import DiceCrossing.CountRow

@[expose] public section
noncomputable section
namespace DiceCrossing
open Finset
open scoped Classical

open Letac Letac.Rolls Polynomial
variable {A B : Die} {P Q F J : ℚ[X]} {f g n m i j k : ℕ}

def Copy (P F : ℚ[X]) (f n : ℕ) := ∀ i < n, (P-X^f*F).coeff i = 0

theorem Copy.base (h : starts P f) : Copy P F f f := by
  intro i hi
  simp [coeff_X_pow_mul',hi.not_ge,h.zero hi]

theorem Copy.next (h : Copy P F f (f+i)) (e : P.coeff (f+i) = F.coeff i) :
    Copy P F f (f+(i+1)) := by
  intro j hj
  rcases lt_or_eq_of_le (show j ≤ f+i by omega) with lt | rflH
  · exact h _ lt
  rw [rflH,coeff_sub,coeff_X_pow_mul',ite_eq_left (by omega),Nat.add_sub_cancel_left,e,sub_self]

theorem Copy.entry (h : Copy P F f (f+i)) (hj : J.coeff 0 = 1) :
    (P*J).coeff (f+i) = (F*J).coeff i + P.coeff (f+i) - F.coeff i := by
  obtain ⟨S,he,hs⟩ := shift_start h
  have e := congrArg (fun x : ℚ[X] => (x*J).coeff (f+i)) he
  simp only [sub_mul,mul_assoc,coeff_sub,coeff_X_pow_mul',ite_eq_left (show f ≤ f+i by omega),
    ite_eq_left le_rfl,Nat.add_sub_cancel_left,Nat.sub_self,mul_coeff_zero,hj,mul_one] at e hs
  linarith

theorem Copy.reverse (h : Copy Q J f (f+i)) (hf : F.coeff 0 = 1) :
    (F*Q).coeff (f+i) = (F*J).coeff i + Q.coeff (f+i) - J.coeff i := by
  rw [mul_comm F Q,mul_comm F J,h.entry hf]

theorem Copy.transport {u : ℕ} (h : Copy P F f n) (q : Copy Q J g m)
    (lt : k < n+m) (e : k=f+i) (e' : k=g+j) (e'' : k=f+g+u) :
    (P*Q).coeff k = (F*Q).coeff i + (P*J).coeff j - (F*J).coeff u := by
  obtain ⟨S,he,_⟩ := shift_start h
  obtain ⟨T,ht,_⟩ := shift_start q
  have z : ((P-X^f*F)*(Q-X^g*J)).coeff k = 0 := by
    rw [he,ht,show X^n*S*(X^m*T)=X^(n+m)*(S*T) by rw [pow_add]; ring,
      coeff_X_pow_mul',ite_eq_right lt.not_ge]
  rw [show (P-X^f*F)*(Q-X^g*J) = P*Q-X^f*(F*Q)-X^g*(P*J)+X^(f+g)*(F*J)
    by rw [pow_add]; ring,coeff_add,coeff_sub,coeff_sub,coeff_X_pow_mul',coeff_X_pow_mul',
    coeff_X_pow_mul',ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
    show k-f=i by omega,show k-g=j by omega,show k-(f+g)=u by omega] at z
  linarith

theorem Copy.hit (h : Copy Q J g (g+i)) (p : starts P f) :
    (P*Q).coeff (f+(g+i)) = (P*J).coeff (f+i) + Q.coeff (g+i) - J.coeff i := by
  obtain ⟨S,rfl,hs⟩ := p
  rw [mul_assoc,mul_assoc,coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left (by omega),
    ite_eq_left (by omega),Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,h.reverse hs]

end DiceCrossing
