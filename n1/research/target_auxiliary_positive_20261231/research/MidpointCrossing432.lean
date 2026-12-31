import NativeCAR432

/-! Exact varying-midpoint generalization of the original native Emission,
Expansion, PairedBlock and Drift. The CAR representation, occupation states,
Klein phase and second quantization are the actual source-derived port;
the only new data are the separate half-side vectors on one shared channel
carrier. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {Q : Type} [Fintype Q] [DecidableEq Q] {J : Type} [Fintype J]

def gramXY (s : J → ℝ) (v w : J → Q → ℂ) (i j : Q) : ℂ :=
  ∑ l, (s l : ℂ) * v l i * star (w l j)

omit [DecidableEq Q] [Fintype Q] in
/-- Upper creation/removal blocks are distinct conjugate-transposes at
different half fields, even though they coincide at one common half field. -/
theorem gramXY_adjoint (s : J → ℝ) (v w : J → Q → ℂ) (i j : Q) :
    star (gramXY s v w j i)=gramXY s w v i j := by
  simp only [gramXY,star_sum,star_mul,Complex.star_def,Complex.conj_ofReal,
    starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

def packedXY (H G : Mat Q) (s : J → ℝ) (v w : J → Q → ℂ) : Mat (Bool × Q) :=
  fun i j =>
    if i.1 then
      if j.1 then -G i.2 j.2 else -gramXY s w v i.2 j.2
    else
      if j.1 then -gramXY s v w i.2 j.2 else H i.2 j.2

omit [DecidableEq Q] [Fintype Q] in
theorem packedXY_hermitian (H G : Mat Q) (s : J → ℝ) (v w : J → Q → ℂ)
    (hH : Hᴴ=H) (hG : Gᴴ=G) : (packedXY H G s v w)ᴴ=packedXY H G s v w := by
  ext i j
  rcases i with ⟨b,i⟩
  rcases j with ⟨c,j⟩
  cases b <;> cases c
  · exact congrFun (congrFun hH i) j
  · change star (-gramXY s w v j i)=-gramXY s v w i j
    rw [star_neg,gramXY_adjoint]
  · change star (-gramXY s v w j i)=-gramXY s w v i j
    rw [star_neg,gramXY_adjoint]
  · change star (-G j i)=-G i j
    rw [star_neg]
    exact congrArg Neg.neg (congrFun (congrFun hG i) j)

theorem emitXY (p : Bool) (v w : Q → ℂ) (X : Carrier Q) :
    both (emit p v) (emit p w) X =
      ∑ i,∑ j,(component p (v i)*component (!p) (w j)) •
        (act p i*X*act (!p) j) := by
  rw [both_apply,emit_star]
  unfold emit
  rw [Finset.sum_mul,Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm (component (!p) _)]

theorem emitCreateXY (v w : Q → ℂ) (X : Carrier Q) :
    both (emit true v) (emit true w) X =
      ∑ i,∑ j,(v i*star (w j)) • (act true i*X*act false j) := by
  rw [emitXY]
  rfl

/-- Removal has the opposite half vectors in its ordered coefficient.
Interchanging i and j is essential, not a conjugate-free renaming. -/
theorem emitRemoveXY (v w : Q → ℂ) (X : Carrier Q) :
    both (emit false v) (emit false w) X =
      ∑ i,∑ j,(w i*star (v j)) • (act false j*X*act true i) := by
  rw [emitXY,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm]
    rfl

omit [DecidableEq Q] in
theorem resolveGramXY (s : J → ℝ) (v w : J → Q → ℂ) (B : Q → Q → Carrier Q) :
    (∑ i,∑ j,gramXY s v w i j • B i j) =
      ∑ l,s l • ∑ i,∑ j,(v l i*star (w l j)) • B i j := by
  simp only [gramXY,Finset.sum_smul,Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun l : J => fun i : Q =>
    ∑ j,s l • (v l i*star (w l j)) • B i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_assoc,mul_smul,Complex.coe_smul]

theorem resolvedCreationXY (s : J → ℝ) (v w : J → Q → ℂ) (X : Carrier Q) :
    (∑ i,∑ j,(-gramXY s v w i j) • ((first true i * secondSide false j) X)) =
      ∑ l,s l • both (emit true (v l)) (emit true (w l)) X := by
  simp only [first_second,holePhase,Bool.false_eq_true,ite_false,Complex.I_mul_I,
    neg_smul,one_smul,smul_neg,neg_neg,emitCreateXY]
  exact resolveGramXY s v w (fun i j => act true i*X*act false j)

theorem resolvedRemovalXY (s : J → ℝ) (v w : J → Q → ℂ) (X : Carrier Q) :
    (∑ i,∑ j,(-gramXY s w v i j) • ((secondSide true i * first false j) X)) =
      ∑ l,s l • both (emit false (v l)) (emit false (w l)) X := by
  simp only [second_first,holePhase,ite_true,mul_neg,Complex.I_mul_I,
    neg_smul,one_smul,smul_neg,neg_neg,emitRemoveXY]
  exact resolveGramXY s w v (fun i j => act false j*X*act true i)

/-- Full exact two-block quadratic action on the actual occupation matrix
carrier, with only the same original trace cancellation hypothesis. -/
theorem decomposeXY (r : State Q) (H G : Mat Q) (s : J → ℝ) (v w : J → Q → ℂ)
    (ht : Matrix.trace G=0) (X : Carrier Q) :
    quantize (twoSides r) (packedXY H G s v w) X =
      many H*X+X*many G+
        ((∑ l,s l • both (emit true (v l)) (emit true (w l)) X)+
          ∑ l,s l • both (emit false (v l)) (emit false (w l)) X) := by
  simp only [quantize,twoSides,packedXY,sideAct,Fintype.sum_prod_type,Fintype.sum_bool,
    Bool.false_eq_true,ite_true,ite_false,Finset.sum_add_distrib,
    sum_apply,add_apply,smul_apply]
  rw [resolved_left,resolved_right _ ht,resolvedCreationXY,resolvedRemovalXY]
  abel

#print axioms gramXY_adjoint
#print axioms packedXY_hermitian
#print axioms emitXY
#print axioms emitCreateXY
#print axioms emitRemoveXY
#print axioms resolveGramXY
#print axioms resolvedCreationXY
#print axioms resolvedRemovalXY
#print axioms decomposeXY
end TwistedVacuum
end
