import YM.CF.Sedge.Pause
/-! Literal original Spark.Org full bijective Fock crossL and
same original read law, exact declaration prefix. No alternate
physical mark or normalizer. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Spark
open Function Fock Finset NormedSpace
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace BigOperators
attribute [local instance] opCStarAlgebra
variable {I J: Type*}[LinearOrder I][Fintype I][LinearOrder J][Fintype J]
variable (E:I≃J)
lemma leap : Surjective (cartsL E):=by
 have ht: Module.finrank ℂ (Wave I)=Module.finrank ℂ (Wave J):=by simp [Wave,Ket, Fintype.card_congr E]
 exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ht (f:=(Fock.hoist E.toEmbedding ∅).toLinearMap)).mp (carts_inj _)
def crossL (A:FC J):FC I:= (Matrix.toEuclideanCLM (n:=Finset I) (𝕜:=ℂ)).symm ((pailL E.toEmbedding ∅).comp ((acts A).comp (Fock.hoist E.toEmbedding ∅)))
lemma crossed (A: FC J) (p:Wave I): cartsL E (acts (crossL E A) p)=acts A (cartsL E p):=by
 let f:=acts A (cartsL E p); obtain ⟨y,h⟩:= leap E (acts A (cartsL E p)); unfold acts crossL; rw [StarAlgEquiv.apply_symm_apply]; change cartsL E (pailL _ ∅ (acts A (cartsL E p)))=_; change _=acts _ _; rw [←h]; rw [show pailL _ _ (cartsL E y)= _ from (pourL E.toEmbedding ∅ (shelfG E) y)]
lemma cx_eq (A:FC J)(B:FC I)(s:∀ x,cartsL E (acts B x)=acts A (cartsL E x)) :crossL E A=B:=by apply Matrix.toEuclideanCLM.injective; apply ContinuousLinearMap.ext; intro x; apply carts_inj E; change cartsL E (acts _ _)=cartsL E (acts _ _); rw [crossed,s]
lemma cxC:Continuous (crossL E):= by
 let F:FC J→ₗ[ℂ] FC I:=
    { toFun:=crossL E
      map_add' a b:=cx_eq _ _ _ fun x=>by rw [act_add,act_add, ←crossed, ←crossed]; exact map_add (Fock.hoist E.toEmbedding ∅) _ _
      map_smul' c y:=cx_eq E (c • y) (c • crossL E y) fun x=> by rw [act_smul,act_smul,carts_s,crossed] }
 exact F.continuous_of_finiteDimensional
lemma cx_m(A B:FC J):crossL E (A*B)=crossL E A * crossL E B:=cx_eq E _ _ fun x=>by rw [act_mul,act_mul,crossed,crossed]
lemma cx_p(i:I):crossL E (put (E i))=put i ∧ crossL E (takeF (E i))=takeF i:=⟨cx_eq _ _ _ (fun _=>hoist_put E.toEmbedding ..),cx_eq _ _ _ (fun x=>hoist_t _ _ (shelfG E) i x)⟩
lemma cCash(x y:Wave I)(P:FC J): inner ℂ x (acts (crossL E P) y)=inner ℂ (cartsL E x) (acts P (cartsL E y)):=by rw [←crossed]; exact (sigh _ _ (shelfG ..) ..).symm
end YM.CF.Spark
end
#print axioms YM.CF.Spark.crossed
#print axioms YM.CF.Spark.cx_m
#print axioms YM.CF.Spark.cx_p
#print axioms YM.CF.Spark.cCash
