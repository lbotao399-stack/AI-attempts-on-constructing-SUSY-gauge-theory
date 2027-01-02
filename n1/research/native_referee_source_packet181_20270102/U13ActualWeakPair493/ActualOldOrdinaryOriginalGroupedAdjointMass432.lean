import ActualOldOrdinaryOriginalGroupedAdjoint432
import ActualOldOrdinaryOriginalBlockProductMass432
/-! Complete original grouped adjoint mass. Reverses actual path
and color entries, uses genuine same-lift Stokes and the same
physical flat block at a doubled spare reserve. No new sign or
fitted endpoint. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1500000
variable {I J Read:Type}
variable {N:ℕ}[NeZero N]

theorem actualOldOrdinaryOriginalGroupedAdjointPathMass432
    (A F F2:ActualCountableColorPath I J Read)(h:ActualOldOrdinaryOriginalShape432 A F)
    (siteI:I→Fin 4→ZMod N)(siteJ:J→Fin 4→ZMod N)(U:Config N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a T:ℝ)(ha:0<a)(hT:0≤T)
    (rF:ActualOldOrdinaryOriginalPathReserve432 (2*a) F F2)
    (hEA:actualOldOrdinaryPathEndpointSupport432 A siteI siteJ)(hEF:actualOldOrdinaryPathEndpointSupport432 F siteI siteJ)
    (hFlat:actualOldOrdinaryOriginalFlatPathScalar432 F)(i:I)(j:J)(p:A.Path i j)(c e:Fin 3)
    (hBall:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,nativeSupDist (siteJ j) (toNativeSite v)≤3*(canonicalRoute (A.lift i j p)).length+2→
      ∀i j:Fin 4,chord (plaquetteGroup U v i j)≤T):
    let G:=actualOldOrdinaryOriginalGroupedEnd432 N A F h.equiv siteI (actualOldOrdinaryOriginalTupleField432 U) readF a
    let D:=actualOldOrdinaryOriginalGroupedEnd432 N A.adj F.adj h.adj.equiv siteJ (actualOldOrdinaryOriginalTupleField432 U) readF a
    D.pricedEntry j i p c e≤G.pricedEntry i j p e c+
      ENNReal.ofReal (4*T*(6/a)^2)*actualOldOrdinaryOriginalPricedBlock432 F2 i j (rF.equiv i j (h.equiv i j p)):=by
  let Fp:=h.equiv i j p
  let G:=actualOldOrdinaryOriginalGroupedEnd432 N A F h.equiv siteI (actualOldOrdinaryOriginalTupleField432 U) readF a
  let D:=actualOldOrdinaryOriginalGroupedEnd432 N A.adj F.adj h.adj.equiv siteJ (actualOldOrdinaryOriginalTupleField432 U) readF a
  by_cases hz:A.coeff i j p=0 ∧ F.coeff i j Fp=0
  · have hZ:D.coeff j i p=0:=by
      simp [D,actualOldOrdinaryOriginalGroupedEnd432,ActualCountableColorPath.adj,ActualOldOrdinaryOriginalShape432.adj,hz.1,show F.coeff i j (h.equiv i j p)=0 from hz.2]
    dsimp only []
    simp [ActualCountableColorPath.pricedEntry,show D.coeff j i p=0 from hZ,D]
  have he:actualOldOrdinaryOriginalRouteEnd432 N (siteI i) (canonicalRoute (A.lift i j p))=siteJ j:=by
    by_cases hn:A.coeff i j p=0
    · rw [h.lift_eq]
      exact actualOldOrdinaryPathEndpointCanonical432 F siteI siteJ hEF i j Fp (fun h0=>hz ⟨hn,h0⟩)
    · exact actualOldOrdinaryPathEndpointCanonical432 A siteI siteJ hEA i j p hn
  let x0:=fromNativeSite (siteI i)
  let y0:=fromNativeSite (siteJ j)
  have hx:siteI i=toNativeSite x0:=by funext μ;exact (fromNativeSiteCoord (siteI i) μ).symm
  have hy:siteJ j=toNativeSite y0:=by funext μ;exact (fromNativeSiteCoord (siteJ j) μ).symm
  obtain ⟨b,hb⟩:=hFlat i j Fp
  have hE:=actualOldOrdinaryOriginalGroupedAdjointEntry432 A F h siteI siteJ U readF a i j p b hb x0 y0 hx hy he T hT hBall c e
  let n:=actualOldOrdinaryReserveLiftLength432 (A.lift i j p)
  let w:=A.weight i j p
  let B:=actualOldOrdinaryOriginalBlockNorm432 (F.coeff i j Fp)
  have hn:0≤n:=by unfold n actualOldOrdinaryReserveLiftLength432;positivity
  have hw:0≤w:=A.weight_nonneg _ _ _
  have hB:0≤B:=actualOldOrdinaryOriginalBlockNormNonneg432 _
  have hb0:‖b‖≤B:=actualOldOrdinaryOriginalFlatScalarBlockCap432 _ b hb
  have hLen:((canonicalRoute (A.lift i j p)).length:ℝ)=n:=by unfold n actualOldOrdinaryReserveLiftLength432 actualOrdinaryEllCoverLength432;rw [canonicalRoute_length]
  have hLen':((canonicalRoute (-A.lift i j p)).length:ℝ)=n:=by
    unfold n actualOldOrdinaryReserveLiftLength432 actualOrdinaryEllCoverLength432
    rw [canonicalRoute_length]
    simp
  have hM:36*n^2*T*Real.exp (a*n)≤(4*T*(6/a)^2)*Real.exp (2*a*n):=by
    have hm:=actualOldOrdinaryOriginalGroupedProductMoment432 a n 0 ha hn (by norm_num)
    simp only [add_zero,mul_zero,Real.exp_zero,mul_one] at hm
    calc
      _=4*T*((3*n)^2*Real.exp (a*n)):=by ring
      _≤4*T*((6/a)^2*Real.exp (2*a*n)):=mul_le_mul_of_nonneg_left hm (by positivity)
      _=_:=by ring
  dsimp only []
  change ENNReal.ofReal (‖D.coeff j i p c e‖*(w*Real.exp (a*(canonicalRoute (-A.lift i j p)).length)))≤_
  rw [hLen']
  have hE':‖D.coeff j i p c e‖≤‖G.coeff i j p e c‖+B*(36*n^2*T):=by
    refine hE.trans ?_
    rw [hLen]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hb0 (by positivity:0≤36*n^2*T))
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hE' (by positivity))).trans ?_
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  have hG:ENNReal.ofReal (‖G.coeff i j p e c‖*(w*Real.exp (a*n)))=G.pricedEntry i j p e c:=by
    unfold ActualCountableColorPath.pricedEntry
    change _=ENNReal.ofReal (‖G.coeff i j p e c‖*(w*Real.exp (a*(canonicalRoute (A.lift i j p)).length)))
    rw [hLen]
  rw [hG]
  apply add_le_add le_rfl
  have hF:=actualOldOrdinaryOriginalReserveBlockWeight432 rF i j Fp
  rw [←h.weight_eq,←h.lift_eq] at hF
  have hR:B*(36*n^2*T)*(w*Real.exp (a*n))≤(4*T*(6/a)^2)*(actualOldOrdinaryOriginalBlockNorm432 (F2.coeff i j (rF.equiv i j Fp))*F2.weight i j (rF.equiv i j Fp)):=by
    calc
      B*(36*n^2*T)*(w*Real.exp (a*n))=(B*w)*(36*n^2*T*Real.exp (a*n)):=by ring
      _≤(B*w)*((4*T*(6/a)^2)*Real.exp (2*a*n)):=mul_le_mul_of_nonneg_left hM (by positivity)
      _=(4*T*(6/a)^2)*(B*(w*Real.exp (2*a*n))):=by ring
      _≤(4*T*(6/a)^2)*(actualOldOrdinaryOriginalBlockNorm432 (F2.coeff i j (rF.equiv i j Fp))*F2.weight i j (rF.equiv i j Fp)):=mul_le_mul_of_nonneg_left hF (by positivity)
  refine (ENNReal.ofReal_le_ofReal hR).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity:0≤4*T*(6/a)^2)]
  rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedAdjointPathMass432
