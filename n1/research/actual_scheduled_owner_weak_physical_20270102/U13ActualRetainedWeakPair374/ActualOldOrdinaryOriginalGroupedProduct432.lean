import ActualOldOrdinaryOriginalGroupedEnd432
/-! The literal original countable product path is a Sigma of
intermediate spin/site and ordered two occurrences. Before
resolving color, its grouped difference is the two signed
constituent residuals plus the common-route Stokes difference.
The two actual flat coefficient matrices must be scalar color
blocks, an explicit source obligation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
set_option maxHeartbeats 1500000
variable {I J K Read:Type}

def actualOldOrdinaryOriginalProductShape432
    (rawA flatA:ActualCountableColorPath I J Read)(rawB flatB:ActualCountableColorPath J K Read)
    (shapeA:∀i j,rawA.Path i j ≃ flatA.Path i j)
    (shapeB:∀j k,rawB.Path j k ≃ flatB.Path j k)(i:I)(k:K):
    (rawA.mul rawB).Path i k ≃ (flatA.mul flatB).Path i k where
  toFun p:=⟨p.1,(shapeA _ _ p.2.1,shapeB _ _ p.2.2)⟩
  invFun p:=⟨p.1,((shapeA _ _).symm p.2.1,(shapeB _ _).symm p.2.2)⟩
  left_inv p:=by rcases p with ⟨j,p,q⟩;simp
  right_inv p:=by rcases p with ⟨j,p,q⟩;simp

theorem actualOldOrdinaryOriginalGroupedProductEq432(N:ℕ)
    (rawA flatA:ActualCountableColorPath I J Read)(rawB flatB:ActualCountableColorPath J K Read)
    (shapeA:∀i j,rawA.Path i j ≃ flatA.Path i j)(shapeB:∀j k,rawB.Path j k ≃ flatB.Path j k)
    (siteI:I→Fin 4→ZMod N)(siteJ:J→Fin 4→ZMod N)
    (Vcolumn:((Fin 4→ZMod N)×Fin 4)→SU2)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(w:ℝ)
    (i:I)(j:J)(k:K)(p:rawA.Path i j)(q:rawB.Path j k)(a b:ℂ)
    (hA:flatA.coeff i j (shapeA i j p)=a•(1:ActualColorBlock))
    (hB:flatB.coeff j k (shapeB j k q)=b•(1:ActualColorBlock)):
    let g₁:=actualOldOrdinaryOriginalPathTransport432 N Vcolumn (siteI i) (canonicalRoute (rawA.lift i j p))
    let g₂:=actualOldOrdinaryOriginalPathTransport432 N Vcolumn (siteJ j) (canonicalRoute (rawB.lift j k q))
    let g:=actualOldOrdinaryOriginalPathTransport432 N Vcolumn (siteI i)
      (canonicalRoute (rawA.lift i j p+rawB.lift j k q))
    let D₁:=(actualOldOrdinaryOriginalGroupedEnd432 N rawA flatA shapeA siteI Vcolumn readF w).coeff i j p
    let D₂:=(actualOldOrdinaryOriginalGroupedEnd432 N rawB flatB shapeB siteJ Vcolumn readF w).coeff j k q
    (actualOldOrdinaryOriginalGroupedEnd432 N (rawA.mul rawB) (flatA.mul flatB)
      (actualOldOrdinaryOriginalProductShape432 rawA flatA rawB flatB shapeA shapeB)
      siteI Vcolumn readF w).coeff i k ⟨j,(p,q)⟩=
      D₁*rawB.coeff j k q+(a•adMatrix g₁)*D₂+
        (a*b)•(adMatrix (g₁*g₂)-adMatrix g):=by
  let X:=rawA.coeff i j p
  let Y:=rawB.coeff j k q
  let F:=flatA.coeff i j (shapeA i j p)
  let G:=flatB.coeff j k (shapeB j k q)
  let g₁:=actualOldOrdinaryOriginalPathTransport432 N Vcolumn (siteI i) (canonicalRoute (rawA.lift i j p))
  let g₂:=actualOldOrdinaryOriginalPathTransport432 N Vcolumn (siteJ j) (canonicalRoute (rawB.lift j k q))
  let g:=actualOldOrdinaryOriginalPathTransport432 N Vcolumn (siteI i)
      (canonicalRoute (rawA.lift i j p+rawB.lift j k q))
  let R₁:=adMatrix g₁
  let R₂:=adMatrix g₂
  let R:=adMatrix g
  change X*Y-F*G*R=(X-F*R₁)*Y+(a•R₁)*(Y-G*R₂)+(a*b)•(adMatrix (g₁*g₂)-R)
  have hFG:F*G*R=(a*b)•R:=by
    change flatA.coeff _ _ _*flatB.coeff _ _ _*R=_
    rw [hA,hB]
    simp [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm a b]
  have hF:F*R₁=a•R₁:=by dsimp [F];rw [hA,smul_mul_assoc,Matrix.one_mul]
  have hG:G*R₂=b•R₂:=by dsimp [G];rw [hB,smul_mul_assoc,Matrix.one_mul]
  have hProd:(a•R₁)*(b•R₂)=(a*b)•(R₁*R₂):=by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [hFG,hF,hG,adjoint_mul]
  calc
    _=(X-a•R₁)*Y+(a•R₁)*(Y-b•R₂)+((a•R₁)*(b•R₂)-(a*b)•R):=by noncomm_ring
    _=_:=by rw [hProd,←smul_sub]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedProductEq432
