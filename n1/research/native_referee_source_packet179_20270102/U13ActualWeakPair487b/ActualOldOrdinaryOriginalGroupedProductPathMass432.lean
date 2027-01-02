import ActualOldOrdinaryOriginalGroupedProductPriced432
import ActualOldOrdinaryOriginalFlatPathScalar432
/-! Literal grouped product complete pathwise price. No arbitrary
independent endpoint: actual nonzero raw or flat path supplies the
same common signed lift endpoint. Each of the two exact constituent
group residuals and the actual common-route Stokes term is paid
using genuine rate-shifted copies of the same paths. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1700000
variable {I J K Read:Type}
variable {N:ℕ}[NeZero N]

theorem actualOldOrdinaryOriginalReserveBlockWeight432{a:ℝ}{A A':ActualCountableColorPath I J Read}
    (h:ActualOldOrdinaryOriginalPathReserve432 a A A')(i:I)(j:J)(p:A.Path i j):
    actualOldOrdinaryOriginalBlockNorm432 (A.coeff i j p)*(A.weight i j p*Real.exp (a*actualOldOrdinaryReserveLiftLength432 (A.lift i j p)))≤
      actualOldOrdinaryOriginalBlockNorm432 (A'.coeff i j (h.equiv i j p))*A'.weight i j (h.equiv i j p):=by
  rw [←h.coeff_eq]
  exact mul_le_mul_of_nonneg_left (h.reserve i j p) (actualOldOrdinaryOriginalBlockNormNonneg432 _)

theorem actualOldOrdinaryOriginalGroupedProductPathMass432
    (A F FA1 FA2:ActualCountableColorPath I J Read)(B H B1 FH2:ActualCountableColorPath J K Read)
    (hA:ActualOldOrdinaryOriginalShape432 A F)(hB:ActualOldOrdinaryOriginalShape432 B H)
    (siteI:I→Fin 4→ZMod N)(siteJ:J→Fin 4→ZMod N)(siteK:K→Fin 4→ZMod N)
    (U:Config N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a T:ℝ)(ha:0<a)(hT:0≤T)
    (rB:ActualOldOrdinaryOriginalPathReserve432 a B B1)
    (rFA:ActualOldOrdinaryOriginalPathReserve432 a F FA1)
    (rFA2:ActualOldOrdinaryOriginalPathReserve432 (2*a) F FA2)
    (rFH2:ActualOldOrdinaryOriginalPathReserve432 (2*a) H FH2)
    (hEA:actualOldOrdinaryPathEndpointSupport432 A siteI siteJ)(hEF:actualOldOrdinaryPathEndpointSupport432 F siteI siteJ)
    (hFlatA:actualOldOrdinaryOriginalFlatPathScalar432 F)(hFlatB:actualOldOrdinaryOriginalFlatPathScalar432 H)
    (i:I)(j:J)(k:K)(p:A.Path i j)(q:B.Path j k)(c e:Fin 3)
    (hBall:∀z:XuGap.ActualFiniteSU2OverlapU01.Site N,
      nativeSupDist (siteI i) (toNativeSite z)≤
       (canonicalRoute (A.lift i j p)++canonicalRoute (B.lift j k q)).length+
        2*(canonicalRoute (A.lift i j p+B.lift j k q)).length+2→
      ∀c e:Fin 4,chord (plaquetteGroup U z c e)≤T):
    let G1:=actualOldOrdinaryOriginalGroupedEnd432 N A F hA.equiv siteI (actualOldOrdinaryOriginalTupleField432 U) readF a
    let G2:=actualOldOrdinaryOriginalGroupedEnd432 N B H hB.equiv siteJ (actualOldOrdinaryOriginalTupleField432 U) readF a
    let G:=actualOldOrdinaryOriginalGroupedEnd432 N (A.mul B) (F.mul H) (hA.mul hB).equiv siteI (actualOldOrdinaryOriginalTupleField432 U) readF a
    G.pricedEntry i k ⟨j,(p,q)⟩ c e≤
      3*actualOldOrdinaryOriginalPricedBlock432 G1 i j p*actualOldOrdinaryOriginalPricedBlock432 B1 j k (rB.equiv j k q)+
      3*actualOldOrdinaryOriginalPricedBlock432 FA1 i j (rFA.equiv i j (hA.equiv i j p))*actualOldOrdinaryOriginalPricedBlock432 G2 j k q+
      ENNReal.ofReal (4*T*(6/a)^2)*actualOldOrdinaryOriginalPricedBlock432 FA2 i j (rFA2.equiv i j (hA.equiv i j p))*
        actualOldOrdinaryOriginalPricedBlock432 FH2 j k (rFH2.equiv j k (hB.equiv j k q)):=by
  let Fp:=hA.equiv i j p
  let Hq:=hB.equiv j k q
  let G1:=actualOldOrdinaryOriginalGroupedEnd432 N A F hA.equiv siteI (actualOldOrdinaryOriginalTupleField432 U) readF a
  let G2:=actualOldOrdinaryOriginalGroupedEnd432 N B H hB.equiv siteJ (actualOldOrdinaryOriginalTupleField432 U) readF a
  let G:=actualOldOrdinaryOriginalGroupedEnd432 N (A.mul B) (F.mul H) (hA.mul hB).equiv siteI (actualOldOrdinaryOriginalTupleField432 U) readF a
  by_cases hzero:A.coeff i j p=0 ∧ F.coeff i j Fp=0
  · dsimp only []
    have hZ:G.coeff i k ⟨j,(p,q)⟩=0:=by
      simp [G,actualOldOrdinaryOriginalGroupedEnd432,ActualCountableColorPath.mul,ActualOldOrdinaryOriginalShape432.mul,
        actualOldOrdinaryOriginalProductShape432,hzero.1,show F.coeff i j (hA.equiv i j p)=0 from hzero.2]
    simp [ActualCountableColorPath.pricedEntry,show G.coeff i k ⟨j,(p,q)⟩=0 from hZ,G]
  have hEnd:actualOldOrdinaryOriginalRouteEnd432 N (siteI i) (canonicalRoute (A.lift i j p))=siteJ j:=by
    by_cases hn:A.coeff i j p=0
    · have hf:F.coeff i j Fp≠0:=fun h=>hzero ⟨hn,h⟩
      rw [hA.lift_eq]
      exact actualOldOrdinaryPathEndpointCanonical432 F siteI siteJ hEF i j Fp hf
    · exact actualOldOrdinaryPathEndpointCanonical432 A siteI siteJ hEA i j p hn
  let x0:=fromNativeSite (siteI i)
  have hx:siteI i=toNativeSite x0:=by funext μ;exact (fromNativeSiteCoord (siteI i) μ).symm
  obtain ⟨α,hα⟩:=hFlatA i j Fp
  obtain ⟨β,hβ⟩:=hFlatB j k Hq
  let X:=actualOldOrdinaryOriginalBlockNorm432 (G1.coeff i j p)
  let Y:=actualOldOrdinaryOriginalBlockNorm432 (G2.coeff j k q)
  let A0:=actualOldOrdinaryOriginalBlockNorm432 (F.coeff i j Fp)
  let B0:=actualOldOrdinaryOriginalBlockNorm432 (H.coeff j k Hq)
  let B0raw:=actualOldOrdinaryOriginalBlockNorm432 (B.coeff j k q)
  let x:=actualOldOrdinaryReserveLiftLength432 (A.lift i j p)
  let y:=actualOldOrdinaryReserveLiftLength432 (B.lift j k q)
  let w:=A.weight i j p
  let t:=B.weight j k q
  let D:ℝ:=((canonicalRoute (A.lift i j p)++canonicalRoute (B.lift j k q)).length+
        2*(canonicalRoute (A.lift i j p+B.lift j k q)).length:ℕ)
  let u:=Real.exp (a*(canonicalRoute (A.lift i j p+B.lift j k q)).length)
  have hα0:‖α‖≤A0:=actualOldOrdinaryOriginalFlatScalarBlockCap432 _ α hα
  have hβ0:‖β‖≤B0:=actualOldOrdinaryOriginalFlatScalarBlockCap432 _ β hβ
  have hX:0≤X:=actualOldOrdinaryOriginalBlockNormNonneg432 _
  have hY:0≤Y:=actualOldOrdinaryOriginalBlockNormNonneg432 _
  have hA0:0≤A0:=actualOldOrdinaryOriginalBlockNormNonneg432 _
  have hB0:0≤B0:=actualOldOrdinaryOriginalBlockNormNonneg432 _
  have hBr:0≤B0raw:=actualOldOrdinaryOriginalBlockNormNonneg432 _
  have hCoeff:=actualOldOrdinaryOriginalGroupedProductBall432 A F B H hA.equiv hB.equiv siteI siteJ U readF a
    i j k p q α β hα hβ x0 hx hEnd T X Y B0raw hT hX hY hBr
    (fun z hz c e=>hBall z (by rwa [hx]) c e)
    (fun c e=>actualOldOrdinaryOriginalBlockEntryLe432 _ c e)
    (fun c e=>actualOldOrdinaryOriginalBlockEntryLe432 _ c e)
    (fun c e=>actualOldOrdinaryOriginalBlockEntryLe432 _ c e) c e
  have hh:‖G.coeff i k ⟨j,(p,q)⟩ c e‖≤3*X*B0raw+3*A0*Y+4*T*D^2*A0*B0:=by
    change ‖G.coeff i k ⟨j,(p,q)⟩ c e‖≤_ 
    refine hCoeff.trans ?_
    change 3*X*B0raw+3*‖α‖*Y+‖α*β‖*(4*D^2*T)≤_
    rw [norm_mul]
    have hp:‖α‖*‖β‖≤A0*B0:=mul_le_mul hα0 hβ0 (norm_nonneg _) hA0
    have hq:3*‖α‖*Y≤3*A0*Y:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα0 (by norm_num)) hY
    have hp':‖α‖*‖β‖*(4*D^2*T)≤A0*B0*(4*D^2*T):=mul_le_mul_of_nonneg_right hp (by positivity)
    nlinarith
  have hx0:0≤x:=by unfold x actualOldOrdinaryReserveLiftLength432;positivity
  have hy0:0≤y:=by unfold y actualOldOrdinaryReserveLiftLength432;positivity
  have hLen:D≤3*(x+y):=actualOldOrdinaryOriginalGroupedProductLength432 _ _
  have hExp:u≤Real.exp (a*(x+y)):=by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ ha.le
    unfold x y actualOldOrdinaryReserveLiftLength432
    rw [canonicalRoute_length]
    unfold actualOrdinaryEllCoverLength432
    exact_mod_cast actualOldOrdinaryCoverLengthAdd432 (A.lift i j p) (B.lift j k q)
  have hScalar:=actualOldOrdinaryOriginalGroupedProductScalarPrice432 a x y w t X Y A0 B0 B0raw T D u
    ha hx0 hy0 (A.weight_nonneg _ _ _) (B.weight_nonneg _ _ _) hX hY hA0 hB0 hBr hT (by positivity) (Real.exp_pos _).le hLen hExp
  have hBt:=actualOldOrdinaryOriginalReserveBlockWeight432 rB j k q
  have hAt:=actualOldOrdinaryOriginalReserveBlockWeight432 rFA i j Fp
  have hAt2:=actualOldOrdinaryOriginalReserveBlockWeight432 rFA2 i j Fp
  have hBt2:=actualOldOrdinaryOriginalReserveBlockWeight432 rFH2 j k Hq
  rw [←hA.weight_eq,←hA.lift_eq] at hAt hAt2
  rw [←hB.weight_eq,←hB.lift_eq] at hBt2
  -- All four rates use same original label, coefficient and lift.
  have hw0:0≤w:=A.weight_nonneg _ _ _
  have ht0:0≤t:=B.weight_nonneg _ _ _
  have hu0:0≤u:=(Real.exp_pos _).le
  dsimp only []
  change ENNReal.ofReal (‖G.coeff i k ⟨j,(p,q)⟩ c e‖*(w*t*u))≤_
  refine (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hh (by positivity)).trans hScalar)).trans ?_
  have hu1:0≤X*(w*Real.exp (a*x)):=by positivity
  have hu2:0≤Y*(t*Real.exp (a*y)):=by positivity
  have h3:0≤3*(X*(w*Real.exp (a*x)))*(B0raw*(t*Real.exp (a*y))):=by positivity
  have h4:0≤3*(A0*(w*Real.exp (a*x)))*(Y*(t*Real.exp (a*y))):=by positivity
  have h5:0≤4*T*(6/a)^2*(A0*(w*Real.exp (2*a*x)))*(B0*(t*Real.exp (2*a*y))):=by positivity
  rw [ENNReal.ofReal_add (add_nonneg h3 h4) h5,ENNReal.ofReal_add h3 h4]
  apply add_le_add
  · apply add_le_add
    · rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num:0≤(3:ℝ))]
      norm_num only [ENNReal.ofReal_ofNat]
      change 3*ENNReal.ofReal (X*(w*Real.exp (a*x)))*ENNReal.ofReal (B0raw*(t*Real.exp (a*y)))≤_
      have hxw:ENNReal.ofReal (X*(w*Real.exp (a*x)))=actualOldOrdinaryOriginalPricedBlock432 G1 i j p:=by
        unfold actualOldOrdinaryOriginalPricedBlock432
        change ENNReal.ofReal (X*(w*Real.exp (a*x)))=ENNReal.ofReal (X*(w*Real.exp (a*(canonicalRoute (A.lift i j p)).length)))
        unfold x actualOldOrdinaryReserveLiftLength432 actualOrdinaryEllCoverLength432
        rw [canonicalRoute_length]
      rw [hxw]
      exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal hBt) _
    · rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num:0≤(3:ℝ))]
      norm_num only [ENNReal.ofReal_ofNat]
      change 3*ENNReal.ofReal (A0*(w*Real.exp (a*x)))*ENNReal.ofReal (Y*(t*Real.exp (a*y)))≤_
      have hyw:ENNReal.ofReal (Y*(t*Real.exp (a*y)))=actualOldOrdinaryOriginalPricedBlock432 G2 j k q:=by
        unfold actualOldOrdinaryOriginalPricedBlock432
        change ENNReal.ofReal (Y*(t*Real.exp (a*y)))=ENNReal.ofReal (Y*(t*Real.exp (a*(canonicalRoute (B.lift j k q)).length)))
        unfold y actualOldOrdinaryReserveLiftLength432 actualOrdinaryEllCoverLength432
        rw [canonicalRoute_length]
      rw [hyw]
      exact mul_le_mul_right' (mul_le_mul_left' (ENNReal.ofReal_le_ofReal hAt) 3) _
  · rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity:0≤4*T*(6/a)^2)]
    exact mul_le_mul' (mul_le_mul_left' (ENNReal.ofReal_le_ofReal hAt2) _) (ENNReal.ofReal_le_ofReal hBt2)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalReserveBlockWeight432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedProductPathMass432
