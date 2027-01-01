import ActualOriginalE2FieldOrderShear
import ActualOriginalCurrentEquationDiracSkew
import XuGap.WardCarried

/-! Full actual FIELD-order Hessian insertion and Haar derivative
on the original normalized-free finite gauge law. Existing native
WardGaussianPath.differential differentiates undivided Gaussian
on the whole exterior algebra; the contact shear is constant in U.
All moving follower derivatives are retained via the actual native
Carried domain. No pointwise Pf/D division or auxiliary source tilt.
This source is not the chronological separated exponential bound. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
open XuGap.Measured
open MeasureTheory Filter
open scoped BigOperators Matrix Topology Matrix.L2OpNorm
variable {n:ℕ}[NeZero n]

def actualOldFieldValue (β:ℝ)(U:Config n):Ket (Slot n):=
  gaugeFactor β U • centeredField U

def actualOldFieldPairInsertion (B:Op n)(U:Config n)(F:Bra (Slot n)):ℂ:=
  (∑j:Slot n,∑k:Slot n,B j k*centeredField U
      (actualFieldOrderRawLetter j (actualFieldOrderRawLetter k F)))/2

/-- Existing exact finite Gaussian pair derivative, but evaluate
on the actual field-order contact-transformed whole follower.
The appended pair commutes because it has even degree. -/
theorem actualOldFieldPairInsertion_eq (B:Op n)(U:Config n)(F:Bra (Slot n)):
    actualOldFieldPairInsertion B U F=
      differential (majoranaMatrix U masslessTuning) B
        (sourceAction (contact n) F):=by
  unfold actualOldFieldPairInsertion differential PairLaw.variation gaussianLaw addPair
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [actualOldRawPairFieldRead,show original U=gaussian (majoranaMatrix U masslessTuning) from rfl]
  rw [even_pair]

/-- Same original density derivative and same physical Ddot
of the actual one-link rotor. This exact response is undivided
even on zero gauge support. -/
def actualOldFieldFixedResponse (R:LinkRotation n)(β:ℝ)
    (U:Config n)(F:Bra (Slot n)):ℂ:=
  velocity R.flow (gaugeFactor β) U * centeredField U F+
    gaugeFactor β U*actualOldFieldPairInsertion
      (charge * massTangent R masslessTuning U) U F

theorem actualOldFieldValue_eq (β:ℝ)(U:Config n)(F:Bra (Slot n)):
    actualOldFieldValue β U F=amplitude β masslessTuning (sourceAction (contact n) F) U:=rfl

theorem actualOldFieldFixedResponse_eq (R:LinkRotation n)(β:ℝ)
    (U:Config n)(F:Bra (Slot n)):
    actualOldFieldFixedResponse R β U F=
      response R β masslessTuning (sourceAction (contact n) F) U:=by
  unfold actualOldFieldFixedResponse response
  rw [actualOldFieldPairInsertion_eq]
  rfl

/-- The exact response is a linear map on the whole field-order
Bra, as required by the native moving-word differential. -/
def actualOldFieldResponseMap (R:LinkRotation n)(β:ℝ)(U:Config n):Ket (Slot n):=
  velocity R.flow (gaugeFactor β) U • centeredField U+
    gaugeFactor β U •
      (differential (majoranaMatrix U masslessTuning)
        (charge*massTangent R masslessTuning U)).comp (sourceAction (contact n))

theorem actualOldFieldResponseMap_apply (R:LinkRotation n)(β:ℝ)(U:Config n)(F:Bra (Slot n)):
    actualOldFieldResponseMap R β U F=actualOldFieldFixedResponse R β U F:=by
  unfold actualOldFieldResponseMap actualOldFieldFixedResponse
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
  rw [actualOldFieldPairInsertion_eq]

theorem actualOldFieldFixedDerivative (R:LinkRotation n)(β:ℝ)
    (U:Config n)(F:Bra (Slot n)):
    HasDerivAt (fun t=>actualOldFieldValue β (R.flow.move t U) F)
      (actualOldFieldFixedResponse R β U F) 0:=by
  simp_rw [actualOldFieldValue_eq,actualOldFieldFixedResponse_eq]
  exact amplitude_derivative R β masslessTuning (sourceAction (contact n) F) U

def actualOldFieldCarriedResponse (R:LinkRotation n)(β:ℝ)
    (x dx:Config n→Bra (Slot n))(U:Config n):ℂ:=
  actualOldFieldValue β U (dx U)+actualOldFieldFixedResponse R β U (x U)

theorem actualOldFieldDead (R:LinkRotation n)(β:ℝ)(U:Config n)
    (hz:gaugeDensity β U=0)(F:Bra (Slot n)):
    actualOldFieldValue β U F=0 ∧ actualOldFieldFixedResponse R β U F=0:=by
  simp [actualOldFieldValue,actualOldFieldFixedResponse,gaugeFactor,hz,
    factor_zero R β U hz]

theorem actualOldFieldCarried_along (R:LinkRotation n)(β:ℝ)
    (x dx:Config n→Bra (Slot n))(h:Carried R x dx)(U:Config n):
    Along R.flow (fun V=>actualOldFieldValue β V (x V)) U:=by
  by_cases hu:WilsonOpen U
  · apply (h U hu).1.regular (actualOldFieldValue β)
    intro F
    simp_rw [actualOldFieldValue_eq]
    exact along_amplitude R β masslessTuning (sourceAction (contact n) F) U
  · apply along_congr (along_const (0:ℂ))
    filter_upwards [supported_ball U hu β] with V hv
    exact (actualOldFieldDead R β V hv (x V)).1

theorem actualOldFieldCarried_derivative (R:LinkRotation n)(β:ℝ)
    (x dx:Config n→Bra (Slot n))(h:Carried R x dx)(U:Config n):
    HasDerivAt (fun t=>actualOldFieldValue β (R.flow.move t U) (x (R.flow.move t U)))
      (actualOldFieldCarriedResponse R β x dx U) 0:=by
  by_cases hu:WilsonOpen U
  · have hd:=(h U hu).2 (fun t=>actualOldFieldValue β (R.flow.move t U))
        (actualOldFieldResponseMap R β U)
        (fun F=>by rw [actualOldFieldResponseMap_apply]; exact actualOldFieldFixedDerivative R β U F)
    simpa only [actualOldFieldCarriedResponse,R.flow.zero,actualOldFieldResponseMap_apply] using hd
  · have hh:=supported_ball U hu β
    have hv:actualOldFieldCarriedResponse R β x dx U=0:=by
      unfold actualOldFieldCarriedResponse
      rw [(actualOldFieldDead R β U hh.self_of_nhds (dx U)).1,
        (actualOldFieldDead R β U hh.self_of_nhds (x U)).2,add_zero]
    rw [hv]
    have ht:Tendsto (fun t=>R.flow.move t U) (𝓝 0) (𝓝 U):=by
      simpa only [ContinuousAt,R.flow.zero] using (R.flow.path U).continuousAt (x:=0)
    apply (hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [ht.eventually hh] with t hp
    exact (actualOldFieldDead R β (R.flow.move t U) hp (x (R.flow.move t U))).1

/-- Exact actual finite Haar Ward equation for one true rotor
and full moving centered FIELD-order follower. The remaining
separated physical bound is not proved by this equality. -/
theorem actualOldFieldCarried_ward (R:LinkRotation n)(β:ℝ)
    (x dx:Config n→Bra (Slot n))(h:Carried R x dx):
    (∫U:Config n,actualOldFieldCarriedResponse R β x dx U ∂linkMeasure n)=0:=by
  have he:velocity R.flow (fun V=>actualOldFieldValue β V (x V))=
      actualOldFieldCarriedResponse R β x dx:=by
    funext U
    exact (actualOldFieldCarried_derivative R β x dx h U).deriv
  rw [←he]
  exact along_haar R (actualOldFieldCarried_along R β x dx h)

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldFieldCarried_ward
