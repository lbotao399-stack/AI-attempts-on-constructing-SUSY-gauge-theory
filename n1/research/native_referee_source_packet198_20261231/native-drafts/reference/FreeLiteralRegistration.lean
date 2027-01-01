import RadialOnlyIdeal
import FreeReferenceRegistration
import FreeReferenceNullPoint
import FreeReflectionBounded
import FreePhysicalChartRows

/-! End-to-end typed registry for the actual free Gaussian reference.
Every remaining large native premise is explicitly the physical
finite-jet / finite-Gaussian assembly sourced in the mathematical
proof. No arbitrary reference, null kernel, rotation, charge, or
positivity field is chosen independently of the actual kernels.
-/
noncomputable section
open LatticeGap LatticeDag.FieldNodes
namespace LinearJets.RadialGaussian

structure LiteralFreeSources where
  finiteRadial:RadialOnly.FiniteClassicalRadialization
  smoothWeyl:∀ Φ:Smooth,Φ.Free→SmoothWeylReadLaws Φ
  covarianceJets:LocalCovarianceJetRealization
  amplitudes:OpenAmplitudeSource
    (concreteFreeOps(RadialOnly.literalGeometry finiteRadial))
  pointDetection:ActualPointGramSource
  -- Exact operator estimate source: actual finite amplitude normal
  -- insertion, weighted distinct annihilation and finite energy
  -- heat margins (no hypothetical positivity premise).
  heatBound:OperatorBound SLabels
    (concreteFreeOps(RadialOnly.literalGeometry finiteRadial))

def literalOps(P:LiteralFreeSources):Ops:=
  concreteFreeOps(RadialOnly.literalGeometry P.finiteRadial)

theorem literalKernel(P:LiteralFreeSources):RadialRaw.OrdinaryFreeKernel:=
  ordinaryKernel_of_literalWeyl P.smoothWeyl

theorem literalPacket(P:LiteralFreeSources):CovariancePacketRelation:=
  packetRelation_of_localJets (literalKernel P)P.covarianceJets

theorem literalReflection(P:LiteralFreeSources):
    ReflectionClauses SLabels GLabels (literalOps P) where
  positive:=actual_reflection_positive _ P.amplitudes
  real:=reflected_word_value (literalPacket P) actualCovarianceExchange _ rfl
  bounded:=actual_reflection_bounded _
  null_star:=reflected_null (literalPacket P)actualCovarianceExchange
  star_star:=reflected_star_star

theorem literalAxioms(P:LiteralFreeSources):Axioms SLabels GLabels(literalOps P) where
  points:=concretePointClauses _
    (actualGradedLabelRows _ actualRadialEvaluation(literalPacket P)actualCovarianceExchange)
  trans:=labels_translation
  rot:=actualRotationClauses _ actualRadialEvaluation(literalPacket P)actualCovarianceExchange
  der:=actualDerivativeClause _ actualRadialEvaluation(literalPacket P)actualCovarianceExchange
  refl:=literalReflection P
  bound:=P.heatBound

theorem literalFreeNull(P:LiteralFreeSources):null GLabels≤freeNull:=
  actual_point_null P.pointDetection actualRadialEvaluation(literalKernel P)

open LevelReadings VacuumTestsFree

def literalReference(P:LiteralFreeSources):Reference:=
  physicalReference (RadialOnly.literalGeometry P.finiteRadial)(literalAxioms P)

theorem literalModelsFree(P:LiteralFreeSources)(n:ℕ):
    ModelsFree (literalReference P)(actualIdentity n):=
  actual_modelsFree (RadialOnly.literalGeometry P.finiteRadial)
    (literalAxioms P)(literalFreeNull P)n

#print axioms LinearJets.RadialGaussian.literalAxioms
#print axioms LinearJets.RadialGaussian.literalModelsFree
end LinearJets.RadialGaussian
