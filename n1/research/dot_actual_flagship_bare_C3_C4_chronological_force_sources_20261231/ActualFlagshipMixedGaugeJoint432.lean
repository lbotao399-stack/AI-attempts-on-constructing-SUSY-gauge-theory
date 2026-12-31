import ActualFlagshipBareJointNoiseSecond432
import ActualFlagshipFivePhysicalMatrixJet432

/-! Actual mixed physical gauge coordinate in the ordinary joint
centered frame. Native BCH source is explicit; the true physical
branch covariance and gauge-invariant normalization give this
coordinate on the actual finite logarithmic germ. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFlagshipMixedGaugeFine432
    (A:FirstStationaryPotential N)(u:ActualJointGaugeSite432 N→ℝ):
    FirstStationaryPotential N:=
  fun e=>(1/2:ℝ)*actualOrdinaryColorBracket
    (fun c=>u (e.1.1,c)+u (e.1.1+Paper.unitStep e.1.2,c))
    (fun c=>A (e.1,c)) e.2

def actualFlagshipMixedGaugeCenter432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (A:FirstStationaryPotential N)(u:ActualJointGaugeSite432 N→ℝ)
    (y:Paper.Lattice M)(c:Fin 3):ℝ:=
  (1/2:ℝ)*(1/(step.L:ℝ)^(4*step.J))*
    ∑ d:ActualFirstVariableOffsetChoice step.L step.J,
      let i:=actualOrdinaryJointSample432 step data y d
      let x:=actualStationaryNativeCenterEquiv N step.L cutF ((data.patch y).site i)
      actualOrdinaryColorBracket
        (fun a=>actualOrdinaryJointRootedFrame1_432 step data cutF read A y i a+
          actualOrdinaryJointCenter1_432 step data cutF read A y a)
        (fun a=>u (x,a)) c

def actualFlagshipMixedGaugeJoint432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (v:ActualJointTangent432 N M→ℝ)(u:ActualJointGaugeSite432 N→ℝ):
    ActualJointTangent432 N M→ℝ:=
  Sum.elim (actualFlagshipMixedGaugeFine432 (fun e=>v (.inl e)) u)
    (fun e=>-actualFlagshipMixedGaugeCenter432 step data cutF read
      (fun f=>v (.inl f)) u e.1 e.2-
      (1/2:ℝ)*actualOrdinaryColorBracket
        (fun c=>v (.inr (e.1,c)))
        (fun c=>actualOrdinaryJointQbox432 step data cutF read u (e.1,c)) e.2)

/-- Actual mixed coefficient of log(exp(s u) exp(t a) exp(-s w)).
The mixed matrix product coefficient is u*a-a*w; the logarithm
subtracts half the product of the two first coefficients. -/
theorem actualFlagshipGaugeFineMixedMatrix432 (u w a:Mat2):
    u*a-a*w-(1/2:ℂ) • ((u-w)*a+a*(u-w))=
      (1/2:ℂ) • ((u+w)*a-a*(u+w)):=by
  simp only [Algebra.smul_def]
  noncomm_ring

/-- Mixed coefficient of log(exp(t chi) exp(-s C0-ts C1)).
The compensation order is physical; the reverse order would
give the wrong commutator sign. -/
theorem actualFlagshipGaugeFrameMixedMatrix432 (chi C0 C1:Mat2):
    -C1-chi*C0+(1/2:ℂ) • (chi*C0+C0*chi)=
      -C1-(1/2:ℂ) • (chi*C0-C0*chi):=by
  simp only [Algebra.smul_def]
  noncomm_ring

end Step17Source.Occupied.Marked
