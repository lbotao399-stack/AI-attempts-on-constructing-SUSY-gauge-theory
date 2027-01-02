import ActualOldOrdinaryOriginalGroupedProductPathMass432
import ActualOldOrdinaryOriginalReverseStokes432
/-! Actual original grouped adjoint: original color conjugate
transpose swaps endpoints and reverses the literal lift. The
reverse canonical transport discrepancy is paid by true local
same-lift Stokes, not falsely set equal. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix ENNReal
set_option maxHeartbeats 1300000
variable {I J Read:Type}
variable {N:ℕ}[NeZero N]

theorem actualOldOrdinaryOriginalGroupedAdjointEq432
    (A F:ActualCountableColorPath I J Read)(h:ActualOldOrdinaryOriginalShape432 A F)
    (siteI:I→Fin 4→ZMod N)(siteJ:J→Fin 4→ZMod N)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(i:I)(j:J)(p:A.Path i j)
    (b:ℂ)(hb:F.coeff i j (h.equiv i j p)=b•(1:ActualColorBlock)):
    let G:=actualOldOrdinaryOriginalGroupedEnd432 N A F h.equiv siteI U readF a
    let D:=actualOldOrdinaryOriginalGroupedEnd432 N A.adj F.adj h.adj.equiv siteJ U readF a
    let g:=actualOldOrdinaryOriginalPathTransport432 N U (siteI i) (canonicalRoute (A.lift i j p))
    let g':=actualOldOrdinaryOriginalPathTransport432 N U (siteJ j) (canonicalRoute (-A.lift i j p))
    D.coeff j i p=(G.coeff i j p)ᴴ+(star b)•(adMatrix g⁻¹-adMatrix g'):=by
  dsimp only []
  let R:=adMatrix (actualOldOrdinaryOriginalPathTransport432 N U (siteI i) (canonicalRoute (A.lift i j p)))
  let R':=adMatrix (actualOldOrdinaryOriginalPathTransport432 N U (siteJ j) (canonicalRoute (-A.lift i j p)))
  have hR:adMatrix (actualOldOrdinaryOriginalPathTransport432 N U (siteI i) (canonicalRoute (A.lift i j p)))⁻¹=Rᴴ:=by
    exact (adjoint_inverse _).trans (Matrix.star_eq_conjTranspose _)
  change (A.coeff i j p)ᴴ-(F.coeff i j (h.equiv i j p))ᴴ*R'=
    (A.coeff i j p-F.coeff i j (h.equiv i j p)*R)ᴴ+(star b)•(_-R')
  rw [hb,hR]
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Matrix.smul_mul,Matrix.one_mul,smul_sub]
  abel

theorem actualOldOrdinaryOriginalGroupedAdjointEntry432
    (A F:ActualCountableColorPath I J Read)(h:ActualOldOrdinaryOriginalShape432 A F)
    (siteI:I→Fin 4→ZMod N)(siteJ:J→Fin 4→ZMod N)(U:Config N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(i:I)(j:J)(p:A.Path i j)
    (b:ℂ)(hb:F.coeff i j (h.equiv i j p)=b•(1:ActualColorBlock))
    (x y:XuGap.ActualFiniteSU2OverlapU01.Site N)(hx:siteI i=toNativeSite x)(hy:siteJ j=toNativeSite y)
    (he:actualOldOrdinaryOriginalRouteEnd432 N (siteI i) (canonicalRoute (A.lift i j p))=siteJ j)
    (T:ℝ)(hT:0≤T)
    (hBall:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,nativeSupDist (siteJ j) (toNativeSite v)≤3*(canonicalRoute (A.lift i j p)).length+2→
      ∀i j:Fin 4,chord (plaquetteGroup U v i j)≤T)(c e:Fin 3):
    let G:=actualOldOrdinaryOriginalGroupedEnd432 N A F h.equiv siteI (actualOldOrdinaryOriginalTupleField432 U) readF a
    let D:=actualOldOrdinaryOriginalGroupedEnd432 N A.adj F.adj h.adj.equiv siteJ (actualOldOrdinaryOriginalTupleField432 U) readF a
    ‖D.coeff j i p c e‖≤‖G.coeff i j p e c‖+‖b‖*(36*((canonicalRoute (A.lift i j p)).length:ℝ)^2*T):=by
  dsimp only []
  rw [actualOldOrdinaryOriginalGroupedAdjointEq432 A F h siteI siteJ (actualOldOrdinaryOriginalTupleField432 U) readF a i j p b hb]
  simp only [Matrix.add_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,norm_star]
  have hs:=actualOldOrdinaryOriginalCanonicalReverseStokesBall432 U x y (A.lift i j p)
    (by rw [←hx,←hy];exact he) T hT (fun v hv i j=>hBall v (by rwa [hy]) i j) c e
  dsimp only [] at hs
  rw [←hx,←hy] at hs
  refine (norm_add_le _ _).trans (add_le_add (by rw [norm_star]) ?_)
  rw [norm_mul,norm_star]
  exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedAdjointEq432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedAdjointEntry432
