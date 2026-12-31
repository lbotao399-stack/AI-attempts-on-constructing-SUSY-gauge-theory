import ActualSignedPermutationCAR432
import ActualPhysicalEvenEndpair432

/-! Exact ordered pair roster. The same list emits the lower term and
its physical reflected opposite-letter term; all pair signs explicit.
No polynomial term or physical site is identified by coefficient value. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

abbrev PairRecord (Q : Type) := ℝ × Bool × Q × Q

def packedPairTerms (k : PairRecord Q) : OrderedPolynomial (Bool × Q) :=
  [((k.1:ℂ),[(k.2.1,(false,k.2.2.1)),(k.2.1,(false,k.2.2.2))]),
   (-(k.1:ℂ),[(!k.2.1,(true,k.2.2.1)),(!k.2.1,(true,k.2.2.2))])]

def packedPairPolynomial (ks : List (PairRecord Q)) : OrderedPolynomial (Bool × Q) :=
  ks.flatMap packedPairTerms

def packedPairLower (ks : List (PairRecord Q)) : Carrier Q :=
  (ks.map fun k => (k.1:ℂ) • lowerPairMatrix k.2.1 k.2.2.1 k.2.2.2).sum

omit [Fintype Q] [DecidableEq Q] in
theorem evaluate_append {X : Type} [NormedRing X] [NormedAlgebra ℂ X]
    (F : Fermions (Bool × Q) X) (a b : OrderedPolynomial (Bool × Q)) :
    evaluatePolynomial F (a++b)=evaluatePolynomial F a+evaluatePolynomial F b := by
  simp [evaluatePolynomial,List.map_append,List.sum_append]

theorem packed_pair_terms_eval (r : State Q) (k : PairRecord Q) :
    evaluatePolynomial (twoSides r) (packedPairTerms k)=
      (k.1:ℂ) • reflectedPairGenerator k.2.1 k.2.2.1 k.2.2.2 := by
  rcases k with ⟨c,p,i,j⟩
  cases p <;> simp [packedPairTerms,evaluatePolynomial,word,letter,twoSides,sideAct,
    reflectedPairGenerator,neg_smul,sub_eq_add_neg]

theorem packed_pair_polynomial_action (r : State Q) (ks : List (PairRecord Q))
    (X : Carrier Q) :
    evaluatePolynomial (twoSides r) (packedPairPolynomial ks) X =
      packedPairLower ks*X+X*(packedPairLower ks)ᴴ := by
  induction ks with
  | nil => simp [packedPairPolynomial,packedPairLower,evaluatePolynomial]
  | cons k ks ih =>
    simp only [packedPairPolynomial,List.flatMap_cons,evaluate_append,packed_pair_terms_eval,
      add_apply,smul_apply,reflected_pair_action,packedPairLower,List.map_cons,List.sum_cons]
    unfold packedPairPolynomial packedPairLower at ih
    rw [ih]
    simp only [add_mul,mul_add,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
      Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,smul_add]
    abel

/-- Signed coordinate pullback is literally invertible, on every
ordered polynomial term including repeated letters. -/
theorem pullPolynomial_inverse {P : Type} [Fintype P] [DecidableEq P]
    (e : Q≃P) (s : Q→ℂ) (hs : ∀ q,s q*s q=1)
    (p : OrderedPolynomial Q) :
    pullPolynomial e s (pullPolynomial e.symm (s∘e.symm) p)=p := by
  have hw (w : List (Letter Q)) :
      pullWord e (pullWord e.symm w)=w := by
    induction w with
    | nil => rfl
    | cons u w ih =>
      simp only [pullWord,List.map_cons,Equiv.symm_symm,Equiv.symm_apply_apply]
      exact congrArg (List.cons u) ih
  have hsign (w : List (Letter Q)) :
      pullSign e.symm (s∘e.symm) w * pullSign e s (pullWord e.symm w)=1 := by
    have h1 : pullSign e.symm (s∘e.symm) w = (w.map fun u=>s u.2).prod := by
      simp [pullSign]
    have h2 : pullSign e s (pullWord e.symm w) = (w.map fun u=>s u.2).prod := by
      simp [pullSign,pullWord,List.map_map,Function.comp_def]
    rw [h1,h2]
    clear h1 h2
    induction w with
    | nil => simp
    | cons u w ih =>
      simp only [List.map_cons,List.prod_cons]
      calc
        _ = (s u.2*s u.2) * ((w.map fun z=>s z.2).prod*(w.map fun z=>s z.2).prod) := by ring
        _ = _ := by rw [hs,ih,one_mul]
  induction p with
  | nil => rfl
  | cons u p ih =>
    simp only [pullPolynomial,List.map_cons]
    change (u.1*pullSign e.symm (s∘e.symm) u.2*
      pullSign e s (pullWord e.symm u.2),pullWord e (pullWord e.symm u.2)) ::
      pullPolynomial e s (pullPolynomial e.symm (s∘e.symm) p)=u::p
    rw [mul_assoc,hsign,mul_one,hw,ih]

end TwistedVacuum
#print axioms TwistedVacuum.packed_pair_terms_eval
#print axioms TwistedVacuum.packed_pair_polynomial_action

#print axioms TwistedVacuum.pullPolynomial_inverse
