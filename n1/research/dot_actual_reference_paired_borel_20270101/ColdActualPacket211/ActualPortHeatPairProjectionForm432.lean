import ActualPortQuaternionicEigenPair432
import ActualPortHeatPairSubsetGaussian432
/-! The genuine rank-two pair projector gives exactly one decomposable
Grassmann two-form.  For v=−J conjugate(u), J real and J²=−1,
J P_uv = conjugate(u)∧conjugate(v); no approximation or inverse. -/
namespace Paper
open YM YM.CF Matrix Finset
noncomputable section
set_option maxHeartbeats 850000
variable {n:Type*}[Fintype n][LinearOrder n]

def actualPortHeatPairProjection432(u v:n→ℂ):Op n:=
  fun i j=>u i*star (u j)+v i*star (v j)
theorem actualPortHeatPairProjectionForm432(J:Op n)(hr:cc J=J)(hJ:J*J= -1)
    (u v:n→ℂ)(hv:v= -actualPortPairConjVector432 J u):
    J*actualPortHeatPairProjection432 u v=
      fun i j=>star (u i)*star (v j)-star (v i)*star (u j):=by
  have hu:J *ᵥ u= -(fun i=>star (v i)):=by
    rw [hv]
    funext i
    change (J *ᵥ u) i = -star (-(actualPortPairConjVector432 J u) i)
    simp only [star_neg,neg_neg]
    unfold actualPortPairConjVector432
    have h:=congrFun (actualPortCCMulVec432 J (fun j=>star (u j))) i
    simpa only [hr,star_star] using h.symm
  have hV:J *ᵥ v=(fun i=>star (u i)):=by
    rw [hv]
    unfold actualPortPairConjVector432
    rw [mulVec_neg,Matrix.mulVec_mulVec,hJ,neg_mulVec,one_mulVec,neg_neg]
  ext i j
  simp only [Matrix.mul_apply,actualPortHeatPairProjection432,mul_add,Finset.sum_add_distrib,
    ←mul_assoc,←Finset.sum_mul]
  change (J *ᵥ u) i*star (u j)+(J *ᵥ v) i*star (v j)=_
  rw [hu,hV,Pi.neg_apply]
  ring

theorem actualPortHeatPairProjectionSquare432(J:Op n)(hr:cc J=J)(hJ:J*J= -1)
    (u v:n→ℂ)(hv:v= -actualPortPairConjVector432 J u):
    actualPortGrassForm432 (J*actualPortHeatPairProjection432 u v)^2=0:=by
  rw [actualPortHeatPairProjectionForm432 J hr hJ u v hv]
  exact actualPortHeatPairFormSquareZero432 (fun i=>star (u i)) (fun i=>star (v i))
end
end Paper
#print axioms Paper.actualPortHeatPairProjectionForm432
#print axioms Paper.actualPortHeatPairProjectionSquare432
