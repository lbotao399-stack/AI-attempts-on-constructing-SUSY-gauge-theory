import ActualFlagshipBareDirectPhysicalRowRead432
import ActualOrdinaryA0StationaryVectorPair432

/-! Actual six-face weighted curl pair equals literal current
meromorphic/regular rank-one K physical row matrix. Only real
p uses Hermitian adjoint; analytic reversal stays −p. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualHistD1RealStar432 (p:HistMomentum)(hr:∀i,(p i).im=0):
    histD1star p=(histD1 p)ᴴ:=by
  ext i I
  unfold histD1star histD1
  simp only [Matrix.transpose_apply,Matrix.conjTranspose_apply,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha:I.val.erase a={i}
  · simp [ha,actualHistQStarReal432 p hr a,histQstar]
  · simp [ha]

theorem actualHistorySixFaceKPair432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(u v:Fin 4→ℂ):
    actualHistorySixFaceGram432 S p u v=
      ∑i:Fin 4,star (u i)*(∑j:Fin 4,actualHistCurvatureK432 S p i j*v j):=by
  let D:=histD1 p
  let H:=actualRegularHsymbol S p
  let z:=H.mulVec (D.mulVec v)
  have he:(∑r:HistTwo,star ((D.mulVec u) r)*z r)=
      ∑i:Fin 4,star (u i)*((Dᴴ).mulVec z) i:=by
    simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,map_sum,map_mul,z]
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hf:actualHistorySixFaceGram432 S p u v=∑r:HistTwo,star ((D.mulVec u) r)*z r:=by
    unfold actualHistorySixFaceGram432
    simp only [z,H,actualRegularHsymbol,Matrix.diagonal_mulVec,Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hf,he]
  simp only [z,Matrix.mulVec_mulVec]
  rw [show Dᴴ=histD1star p from (actualHistD1RealStar432 p hr).symm]
  simp [actualHistCurvatureK432,D,H,Matrix.mul_assoc,Matrix.mulVec,dotProduct]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistorySixFaceKPair432
