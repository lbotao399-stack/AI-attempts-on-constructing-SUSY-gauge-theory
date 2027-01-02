import ActualOccupiedCountableColourPath432
import ActualOldOrdinaryOriginalTransportDifference432
/-! Actual historical whole-color grouped End source,
ActualOccupiedSharpOpenPathBank432 blob bbb8cdb5: exact raw path
and flat path equivalence, original raw lift and signed direct
route, original support raw.reads ++ direct stored reads mapped
by readColumn, raw weight times exp(length). Native SU2 adjoint;
no replacement of full color by independent entries. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
set_option maxHeartbeats 1000000
variable {I J Read:Type}

def actualOldOrdinaryOriginalGroupedEnd432(N:ℕ)
    (raw flat:ActualCountableColorPath I J Read)(shape:∀i j,raw.Path i j ≃ flat.Path i j)
    (site:I→Fin 4→ZMod N)(Vcolumn:((Fin 4→ZMod N)×Fin 4)→SU2)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ):ActualCountableColorPath I J Read where
  Path:=raw.Path
  coeff i j p:=raw.coeff i j p-flat.coeff i j (shape i j p)*
    adMatrix (actualOldOrdinaryOriginalPathTransport432 N Vcolumn (site i)
      (canonicalRoute (raw.lift i j p)))
  lift:=raw.lift
  reads i j p:=raw.reads i j p++(actualOldOrdinaryOriginalReadList432 N (site i)
      (canonicalRoute (raw.lift i j p))).flatMap readF
  weight i j p:=raw.weight i j p*Real.exp (a*(canonicalRoute (raw.lift i j p)).length)
  weight_nonneg i j p:=mul_nonneg (raw.weight_nonneg i j p) (Real.exp_pos _).le

theorem actualOldOrdinaryOriginalGroupedEndSignedChange432(N:ℕ)
    (rawA rawB flat:ActualCountableColorPath I J Read)
    (shapeAB:∀i j,rawA.Path i j ≃ rawB.Path i j)(shape:∀i j,rawA.Path i j ≃ flat.Path i j)
    (hLift:∀i j p,rawB.lift i j (shapeAB i j p)=rawA.lift i j p)
    (site:I→Fin 4→ZMod N)(A B:((Fin 4→ZMod N)×Fin 4)→SU2)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(i:I)(j:J)(p:rawA.Path i j):
    let route:=canonicalRoute (rawA.lift i j p)
    (actualOldOrdinaryOriginalGroupedEnd432 N rawA flat shape site A readF a).coeff i j p-
      (actualOldOrdinaryOriginalGroupedEnd432 N rawB flat
        (fun i j=>(shapeAB i j).symm.trans (shape i j)) site B readF a).coeff i j (shapeAB i j p)=
      (rawA.coeff i j p-rawB.coeff i j (shapeAB i j p))-
      flat.coeff i j (shape i j p)*
        (adMatrix (actualOldOrdinaryOriginalPathTransport432 N A (site i) route)-
          adMatrix (actualOldOrdinaryOriginalPathTransport432 N B (site i) route)):=by
  dsimp only []
  unfold actualOldOrdinaryOriginalGroupedEnd432
  dsimp only []
  rw [hLift]
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  noncomm_ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedEndSignedChange432
