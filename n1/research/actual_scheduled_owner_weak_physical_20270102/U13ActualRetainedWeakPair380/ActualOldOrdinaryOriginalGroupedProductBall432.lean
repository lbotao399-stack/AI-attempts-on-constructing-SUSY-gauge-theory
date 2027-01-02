import ActualOldOrdinaryOriginalGroupedProduct432
import ActualOldOrdinaryOriginalStokesPhysicalBall432
/-! Actual original countable grouped product entry under true
local physical plaquette ball. Whole color cancellation p374
is used first; only then resolve finite three-color entries.
Constituent grouped prices and actual flat scalar coefficients
remain explicit original-source inputs. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators Matrix
set_option maxHeartbeats 1500000
variable {I J K Read:Type}
variable {N:ℕ}[NeZero N]

theorem actualOldOrdinaryOriginalColorProductEntry432(A B:ActualColorBlock)(a b:ℝ)
    (ha:0≤a)(hb:0≤b)(hA:∀c e,‖A c e‖≤a)(hB:∀c e,‖B c e‖≤b)(c e:Fin 3):
    ‖(A*B) c e‖≤3*a*b:=by
  rw [Matrix.mul_apply]
  calc
    _≤∑k:Fin 3,‖A c k*B k e‖:=norm_sum_le _ _
    _≤∑k:Fin 3,a*b:=Finset.sum_le_sum fun k _=>by
      rw [norm_mul];exact mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) ha
    _=_:=by simp [Fin.sum_univ_three];ring

theorem actualOldOrdinaryOriginalGroupedProductBall432
    (rawA flatA:ActualCountableColorPath I J Read)(rawB flatB:ActualCountableColorPath J K Read)
    (shapeA:∀i j,rawA.Path i j ≃ flatA.Path i j)(shapeB:∀j k,rawB.Path j k ≃ flatB.Path j k)
    (siteI:I→Fin 4→ZMod N)(siteJ:J→Fin 4→ZMod N)
    (U:Config N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(v:ℝ)
    (i:I)(j:J)(k:K)(p:rawA.Path i j)(q:rawB.Path j k)(a b:ℂ)
    (hA:flatA.coeff i j (shapeA i j p)=a•(1:ActualColorBlock))
    (hB:flatB.coeff j k (shapeB j k q)=b•(1:ActualColorBlock))
    (x:XuGap.ActualFiniteSU2OverlapU01.Site N)(hx:siteI i=toNativeSite x)
    (hy:actualOldOrdinaryOriginalRouteEnd432 N (siteI i) (canonicalRoute (rawA.lift i j p))=siteJ j)
    (T ε₁ ε₂ B:ℝ)(hT:0≤T)(h₁:0≤ε₁)(h₂:0≤ε₂)(hB0:0≤B)
    (hBall:∀z:XuGap.ActualFiniteSU2OverlapU01.Site N,
      nativeSupDist (toNativeSite x) (toNativeSite z)≤
       (canonicalRoute (rawA.lift i j p)++canonicalRoute (rawB.lift j k q)).length+
        2*(canonicalRoute (rawA.lift i j p+rawB.lift j k q)).length+2→
      ∀c e:Fin 4,chord (plaquetteGroup U z c e)≤T)
    (hBprice:∀c e,‖rawB.coeff j k q c e‖≤B)
    (hD₁:∀c e,‖(actualOldOrdinaryOriginalGroupedEnd432 N rawA flatA shapeA siteI
        (actualOldOrdinaryOriginalTupleField432 U) readF v).coeff i j p c e‖≤ε₁)
    (hD₂:∀c e,‖(actualOldOrdinaryOriginalGroupedEnd432 N rawB flatB shapeB siteJ
        (actualOldOrdinaryOriginalTupleField432 U) readF v).coeff j k q c e‖≤ε₂)
    (c e:Fin 3):
    let D:ℝ:=((canonicalRoute (rawA.lift i j p)++canonicalRoute (rawB.lift j k q)).length+
        2*(canonicalRoute (rawA.lift i j p+rawB.lift j k q)).length:ℕ)
    ‖(actualOldOrdinaryOriginalGroupedEnd432 N (rawA.mul rawB) (flatA.mul flatB)
      (actualOldOrdinaryOriginalProductShape432 rawA flatA rawB flatB shapeA shapeB)
      siteI (actualOldOrdinaryOriginalTupleField432 U) readF v).coeff i k ⟨j,(p,q)⟩ c e‖≤
      3*ε₁*B+3*‖a‖*ε₂+‖a*b‖*(4*D^2*T):=by
  let F:=actualOldOrdinaryOriginalTupleField432 U
  let g₁:=actualOldOrdinaryOriginalPathTransport432 N F (siteI i) (canonicalRoute (rawA.lift i j p))
  let g₂:=actualOldOrdinaryOriginalPathTransport432 N F (siteJ j) (canonicalRoute (rawB.lift j k q))
  let g:=actualOldOrdinaryOriginalPathTransport432 N F (siteI i)
    (canonicalRoute (rawA.lift i j p+rawB.lift j k q))
  let D₁:=(actualOldOrdinaryOriginalGroupedEnd432 N rawA flatA shapeA siteI F readF v).coeff i j p
  let D₂:=(actualOldOrdinaryOriginalGroupedEnd432 N rawB flatB shapeB siteJ F readF v).coeff j k q
  let D:ℝ:=((canonicalRoute (rawA.lift i j p)++canonicalRoute (rawB.lift j k q)).length+
        2*(canonicalRoute (rawA.lift i j p+rawB.lift j k q)).length:ℕ)
  have hEq:=actualOldOrdinaryOriginalGroupedProductEq432 N rawA flatA rawB flatB shapeA shapeB
    siteI siteJ F readF v i j k p q a b hA hB
  dsimp only [] at hEq
  dsimp only []
  rw [hEq]
  change ‖(D₁*rawB.coeff j k q+(a•adMatrix g₁)*D₂+
    (a*b)•(adMatrix (g₁*g₂)-adMatrix g)) c e‖≤_
  have hSt:‖adMatrix (g₁*g₂) c e-adMatrix g c e‖≤4*D^2*T:=by
    have hh:=actualOldOrdinaryOriginalCanonicalProductStokesBall432 U x (siteJ j)
      (rawA.lift i j p) (rawB.lift j k q) (by rw [←hx];exact hy) T hT hBall c e
    simpa only [g₁,g₂,g,hx,F,D] using hh
  have hD₁':∀c e,‖D₁ c e‖≤ε₁:=hD₁
  have hD₂':∀c e,‖D₂ c e‖≤ε₂:=hD₂
  have hₐ:∀i j,‖(a•adMatrix g₁) i j‖≤‖a‖:=by
    intro i j
    change ‖a*adMatrix g₁ i j‖≤_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (actualOldOrdinaryOriginalAdjointEntry432 g₁ i j)
  have hP:=actualOldOrdinaryOriginalColorProductEntry432 D₁ (rawB.coeff j k q)
    ε₁ B h₁ hB0 hD₁' hBprice c e
  have hQ:=actualOldOrdinaryOriginalColorProductEntry432 (a•adMatrix g₁) D₂
    ‖a‖ ε₂ (norm_nonneg _) h₂ hₐ hD₂' c e
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  have hR:‖(a*b)*(adMatrix (g₁*g₂) c e-adMatrix g c e)‖≤‖a*b‖*(4*D^2*T):=by
    rw [norm_mul];exact mul_le_mul_of_nonneg_left hSt (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hP hQ)) hR)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalColorProductEntry432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedProductBall432
