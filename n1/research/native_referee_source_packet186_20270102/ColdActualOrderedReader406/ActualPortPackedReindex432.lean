import ActualBufferedSparkCrossL432
import YM.CF.Sedge.Fleet
/-! Literal bijective Fock relabel of the actual marked reference,
quantized heat and paired seed. Uses the original Spark.crossL and
original hoist; no choice of relative phase. -/
namespace Paper
open YM YM.CF YM.CF.Fock YM.CF.Spark Matrix Finset
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace BigOperators
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1200000
variable {n m:Type*}[Fintype n][LinearOrder n][Fintype m][LinearOrder m]
def actualPortCrossLinear432(E:n≃m):FC m→ₗ[ℂ]FC n where
  toFun:=crossL E
  map_add' a b:=cx_eq _ _ _ fun x=>by
    rw [act_add,act_add,←crossed,←crossed]
    exact map_add (Fock.hoist E.toEmbedding ∅) _ _
  map_smul' c y:=cx_eq E (c • y) (c • crossL E y) fun x=>by rw [act_smul,act_smul,carts_s,crossed]
def actualPortCrossAlg432(E:n≃m):FC m→ₐ[ℂ]FC n:=
  AlgHom.ofLinearMap (actualPortCrossLinear432 E)
    (cx_eq E 1 1 (fun x=>by rw [act_one,act_one])) (cx_m E)
theorem actualPortCrossCoupl432(E:n≃m)(C:Op n):
    crossL E (coupl (portW E C))=coupl C:=by
  unfold coupl squareP
  change actualPortCrossLinear432 E _=_
  simp only [map_smul,map_sum]
  congr 1
  symm
  apply Fintype.sum_equiv E _ _
  intro i
  apply Fintype.sum_equiv E _ _
  intro j
  simp only [actualPortCrossLinear432,LinearMap.coe_mk,AddHom.coe_mk,cx_m,(cx_p E i).1,(cx_p E j).1,
    portW,Matrix.submatrix_apply,Equiv.symm_apply_apply]
theorem actualPortCartsVac432(E:n≃m):cartsL E (vacuum n)=vacuum m:=by
  unfold vacuum cartsL
  rw [hoops,knot_empty]
theorem actualPortCartsPairWave432(E:n≃m)(C:Op n):
    cartsL E (pairWave C)=pairWave (portW E C):=by
  unfold pairWave
  change (Fock.hoist E.toEmbedding ∅) _=_
  rw [map_sum,Fintype.card_congr E]
  apply Finset.sum_congr rfl
  intro k hk
  unfold pairTerm
  rw [map_smul]
  congr 1
  change cartsL E (acts (coupl C^k) (vacuum n))=_
  have h:crossL E (coupl (portW E C)^k)=coupl C^k:=by
    change actualPortCrossAlg432 E _=_
    rw [map_pow]
    exact congrArg (fun A:FC n=>A^k) (actualPortCrossCoupl432 E C)
  rw [←h,crossed,actualPortCartsVac432]
theorem actualPortCrossPackedRead432(E:n≃m)(P C H:Op n)(hP:IsStarProjection P)(hC:Cᵀ= -C)(M:FC m):
    star (inner ℂ (filled P C) (acts (crossL E M) (acts (quant H) (pairWave C))))=
      star (inner ℂ (filled (portW E P) (portW E C))
        (acts M (acts (quant (portW E H)) (pairWave (portW E C))))) :=by
  rw [cCash,←relabelF E hC hP]
  have h:cartsL E (acts (quant H) (pairWave C))=
      acts (quant (portW E H)) (pairWave (portW E C)):=by
    change Fock.hoist E.toEmbedding ∅ _=_
    rw [freezes _ _ (shelfG E),flexL]
    exact congrArg (acts (quant (portW E H))) (actualPortCartsPairWave432 E C)
  rw [h]
end
end Paper
#print axioms Paper.actualPortCrossCoupl432
#print axioms Paper.actualPortCartsPairWave432
#print axioms Paper.actualPortCrossPackedRead432
