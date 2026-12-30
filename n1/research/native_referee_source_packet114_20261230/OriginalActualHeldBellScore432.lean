import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Exact fixed-order scores of the original held density. Every
Bell term is a finite list of actual positive derivative orders;
one differentiation adds a singleton or hits one literal factor.
No enumeration of Gaussian coordinates nor independent log score. -/
noncomputable section
namespace XuGap.OriginalActualHeldBellScore432

def strike : List ℕ→List (List ℕ)
  | []=>[]
  | i::l=>((i+1)::l)::(strike l).map (List.cons i)

def bell : ℕ→List (List ℕ)
  | 0=>[[]]
  | n+1=>(bell n).flatMap (fun l=>(1::l)::strike l)

def evalTerm (f:ℕ→ℂ) (l:List ℕ):ℂ:=(l.map f).prod

def evalTerms (f:ℕ→ℂ) (L:List (List ℕ)):ℂ:=(L.map (evalTerm f)).sum

theorem evalTerms_append (f:ℕ→ℂ) (L K:List (List ℕ)):
    evalTerms f (L++K)=evalTerms f L+evalTerms f K:=by
  simp [evalTerms]

theorem evalTerms_cons_map (f:ℕ→ℂ) (i:ℕ) (L:List (List ℕ)):
    evalTerms f (L.map (List.cons i))=f i*evalTerms f L:=by
  induction L with
  | nil=>simp [evalTerms]
  | cons l L ih =>
    simp only [List.map_cons,evalTerms,List.sum_cons,evalTerm,List.prod_cons]
    change f i*evalTerm f l+evalTerms f (L.map (List.cons i))=
      f i*(evalTerm f l+evalTerms f L)
    rw [ih,mul_add]

theorem evalTerms_bell_succ (f:ℕ→ℂ) (n:ℕ):
    evalTerms f (bell (n+1))=
      f 1*evalTerms f (bell n)+evalTerms f ((bell n).flatMap strike):=by
  rw [bell]
  generalize bell n = L
  induction L with
  | nil=>simp [evalTerms]
  | cons l L ih=>
    rw [List.flatMap_cons,List.flatMap_cons,evalTerms_append,evalTerms_append]
    change (evalTerm f (1::l)+evalTerms f (strike l))+
      evalTerms f (L.flatMap (fun l=>(1::l)::strike l))=
      f 1*(evalTerm f l+evalTerms f L)+
        (evalTerms f (strike l)+evalTerms f (L.flatMap strike))
    rw [ih]
    simp only [evalTerm,List.map_cons,List.prod_cons]
    ring

theorem term_derivative (F:ℕ→ℝ→ℂ) (x:ℝ) (l:List ℕ)
    (h:∀ i∈l,HasDerivAt (F i) (F (i+1) x) x):
    HasDerivAt (fun t=>evalTerm (fun i=>F i t) l)
      (evalTerms (fun i=>F i x) (strike l)) x:=by
  induction l with
  | nil=>simpa [evalTerm,evalTerms,strike] using hasDerivAt_const x (1:ℂ)
  | cons i l ih=>
    have h1:=h i (List.mem_cons_self)
    have h2:=ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))
    have hh:=h1.mul h2
    have he:evalTerms (fun j=>F j x) (strike (i::l))=
        F (i+1) x*evalTerm (fun j=>F j x) l+
          F i x*evalTerms (fun j=>F j x) (strike l):=by
      change evalTerm (fun j=>F j x) ((i+1)::l)+
        evalTerms (fun j=>F j x) ((strike l).map (List.cons i))=_
      rw [evalTerms_cons_map]
      rfl
    rw [he]
    change HasDerivAt (fun t=>F i t*evalTerm (fun j=>F j t) l) _ x
    exact hh

theorem terms_derivative (F:ℕ→ℝ→ℂ) (x:ℝ) (L:List (List ℕ))
    (h:∀ l∈L,∀ i∈l,HasDerivAt (F i) (F (i+1) x) x):
    HasDerivAt (fun t=>evalTerms (fun i=>F i t) L)
      (evalTerms (fun i=>F i x) (L.flatMap strike)) x:=by
  induction L with
  | nil=>simpa [evalTerms] using hasDerivAt_const x (0:ℂ)
  | cons l L ih=>
    have h1:=term_derivative F x l (h l List.mem_cons_self)
    have h2:=ih (fun m hm i hi=>h m (List.mem_cons_of_mem _ hm) i hi)
    change HasDerivAt (fun t=>evalTerm (fun i=>F i t) l+evalTerms (fun i=>F i t) L)
      (evalTerms (fun i=>F i x) (strike l++L.flatMap strike)) x
    rw [evalTerms_append]
    exact h1.add h2

theorem strike_orders (l m:List ℕ) (hm:m∈strike l) (hp:∀ i∈l,0 < i):
    m.sum=l.sum+1 ∧ ∀ i∈m,0 < i:=by
  induction l generalizing m with
  | nil=>simp [strike] at hm
  | cons a l ih=>
    simp only [strike,List.mem_cons,List.mem_map] at hm
    rcases hm with rfl|⟨p,hp',rfl⟩
    · constructor
      · simp only [List.sum_cons]; omega
      · intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · omega
        · exact hp i (List.mem_cons_of_mem _ hi)
    · obtain ⟨hs,hpos⟩:=ih p hp' (fun i hi=>hp i (List.mem_cons_of_mem _ hi))
      constructor
      · simp only [List.sum_cons]; omega
      · intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · exact hp _ List.mem_cons_self
        · exact hpos _ hi

theorem bell_orders (n:ℕ) (l:List ℕ) (hl:l∈bell n):
    l.sum=n ∧ ∀ i∈l,0 < i:=by
  induction n generalizing l with
  | zero=>
    have he:l=[]:=by simpa [bell] using hl
    subst l
    simp
  | succ n ih=>
    obtain ⟨m,hm,hml⟩:=List.mem_flatMap.mp hl
    obtain ⟨hs,hp⟩:=ih m hm
    rcases List.mem_cons.mp hml with rfl|hstrike
    · constructor
      · simp only [List.sum_cons]; omega
      · intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · omega
        · exact hp _ hi
    · simpa [hs] using strike_orders m l hstrike hp

theorem order_le_sum (l:List ℕ) (i:ℕ) (hi:i∈l):i≤l.sum:=by
  induction l with
  | nil=>simp at hi
  | cons a l ih=>
    rcases List.mem_cons.mp hi with rfl|hi
    · simp
    · simpa using (ih hi).trans (Nat.le_add_left _ _)

theorem density_score_step (κ:ℂ) (F:ℕ→ℝ→ℂ) (x:ℝ) (n:ℕ)
    (h:∀ i≤n,HasDerivAt (F i) (F (i+1) x) x):
    HasDerivAt (fun t=>κ*Complex.exp (F 0 t)*evalTerms (fun i=>F i t) (bell n))
      (κ*Complex.exp (F 0 x)*evalTerms (fun i=>F i x) (bell (n+1))) x:=by
  have h0:=((h 0 (Nat.zero_le _)).cexp).const_mul κ
  have hB:=terms_derivative F x (bell n) (fun l hl i hi=>h i
    ((order_le_sum l i hi).trans_eq (bell_orders n l hl).1))
  have hh:=h0.mul hB
  rw [evalTerms_bell_succ]
  have he:κ*Complex.exp (F 0 x)*
      (F 1 x*evalTerms (fun i=>F i x) (bell n)+evalTerms (fun i=>F i x) ((bell n).flatMap strike))=
      (κ*(Complex.exp (F 0 x)*F 1 x))*evalTerms (fun i=>F i x) (bell n)+
        (κ*Complex.exp (F 0 x))*evalTerms (fun i=>F i x) ((bell n).flatMap strike):=by ring
  rw [he]
  exact hh

theorem pos_length_le_sum (l:List ℕ) (h:∀ i∈l,0 < i):l.length≤l.sum:=by
  induction l with
  | nil=>simp
  | cons i l ih=>
    have hi:=h i List.mem_cons_self
    have hh:=ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))
    simp
    omega

theorem term_norm (f:ℕ→ℂ) (l:List ℕ) (A:ℝ) (hA:0≤A) (h:∀ i∈l,‖f i‖≤A):
    ‖evalTerm f l‖≤A^l.length:=by
  induction l with
  | nil=>simp [evalTerm]
  | cons i l ih=>
    have hi:=h i List.mem_cons_self
    have hh:=ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))
    simp only [evalTerm,List.map_cons,List.prod_cons,norm_mul,List.length_cons,pow_succ]
    exact (mul_le_mul hi hh (norm_nonneg _) hA).trans_eq (mul_comm _ _)

theorem terms_norm (f:ℕ→ℂ) (L:List (List ℕ)) (A:ℝ)
    (h:∀ l∈L,‖evalTerm f l‖≤A):
    ‖evalTerms f L‖≤(L.length:ℝ)*A:=by
  induction L with
  | nil=>simp [evalTerms]
  | cons l L ih=>
    have h1:=h l List.mem_cons_self
    have h2:=ih (fun m hm=>h m (List.mem_cons_of_mem _ hm))
    change ‖evalTerm f l+evalTerms f L‖≤((L.length+1:ℕ):ℝ)*A
    exact (norm_add_le _ _).trans (by push_cast; linarith)

theorem actual_bell_norm (f:ℕ→ℂ) (n:ℕ) (A:ℝ) (hA:1≤A)
    (h:∀ i,0 < i→i≤n→‖f i‖≤A):
    ‖evalTerms f (bell n)‖≤((bell n).length:ℝ)*A^n:=by
  apply terms_norm
  intro l hl
  obtain ⟨hs,hp⟩:=bell_orders n l hl
  have ht:=term_norm f l A (by linarith) (fun i hi=>h i (hp i hi) ((order_le_sum l i hi).trans_eq hs))
  exact ht.trans (pow_le_pow_right₀ hA ((pos_length_le_sum l hp).trans_eq hs))

end XuGap.OriginalActualHeldBellScore432
#print axioms XuGap.OriginalActualHeldBellScore432.evalTerms_append
#print axioms XuGap.OriginalActualHeldBellScore432.evalTerms_cons_map
#print axioms XuGap.OriginalActualHeldBellScore432.evalTerms_bell_succ
#print axioms XuGap.OriginalActualHeldBellScore432.term_derivative
#print axioms XuGap.OriginalActualHeldBellScore432.terms_derivative
#print axioms XuGap.OriginalActualHeldBellScore432.strike_orders
#print axioms XuGap.OriginalActualHeldBellScore432.bell_orders
#print axioms XuGap.OriginalActualHeldBellScore432.order_le_sum
#print axioms XuGap.OriginalActualHeldBellScore432.density_score_step
#print axioms XuGap.OriginalActualHeldBellScore432.pos_length_le_sum
#print axioms XuGap.OriginalActualHeldBellScore432.term_norm
#print axioms XuGap.OriginalActualHeldBellScore432.terms_norm
#print axioms XuGap.OriginalActualHeldBellScore432.actual_bell_norm
