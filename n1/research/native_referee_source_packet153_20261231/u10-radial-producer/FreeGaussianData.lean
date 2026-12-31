import FreeGaussianPoint
import Mathlib.LinearAlgebra.Multilinear.DFinsupp

/-! Actual free point/Schwinger data constructors, no Axioms assumed.
Uses the universal finitely supported multilinear extension rather than
manually extending finite supports when a coefficient cancels. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.FieldNodes
namespace LinearJets
namespace RadialGaussian

/-- Multilinear extension of the Wick word kernel. -/
def dfinsuppMoment {k : ℕ} (x : Fin k → R4) :
    MultilinearMap ℂ (fun _ : Fin k => Π₀ _ : FreeMonoid Factor, ℂ) ℂ :=
  MultilinearMap.fromDFinsuppEquiv (fun _ : Fin k => FreeMonoid Factor) ℂ
    (fun w => MultilinearMap.mkPiRing ℂ (Fin k) (wickWord x w))

def coefficients : Raw →ₗ[ℂ] (Π₀ _ : FreeMonoid Factor, ℂ) :=
  (finsuppLequivDFinsupp ℂ).toLinearMap.comp
    FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap

def rawMomentML {k : ℕ} (x : Fin k → R4) :
    MultilinearMap ℂ (fun _ : Fin k => Raw) ℂ :=
  (dfinsuppMoment x).compLinearMap (fun _ => coefficients)

/-- Actual Wick point multilinear map on full radial raw fields. -/
def pointRawML {k : ℕ} (x : Fin k → E4) :
    MultilinearMap ℂ (fun _ : Fin k => Raw) ℂ :=
  (rawMomentML (fun i => oldCoords (x i))).compLinearMap
    (fun _ => RadialRaw.expand.toLinearMap)

/-- Any vector-space section of the fixed classical quotient.
Point moments are independent of this arbitrary section once the
radial Wick descent lemma is proved. No filtered derivative lift
is obtained from this section. -/
def classicalSection : Classical →ₗ[ℂ] Raw :=
  Classical.choose
    (classicalZero.mkQ.exists_rightInverse_of_surjective classicalZero.range_mkQ)

theorem classicalSection_right :
    classicalZero.mkQ.comp classicalSection = LinearMap.id :=
  Classical.choose_spec
    (classicalZero.mkQ.exists_rightInverse_of_surjective classicalZero.range_mkQ)

def labelRepresentative : Label →ₗ[ℂ] Raw :=
  classicalSection.comp labels.subtype

/-- The actual candidate free point functions, already native
multilinear maps on Label, not supplied as hypothetical data. -/
def G : Points := fun k x =>
  (pointRawML x).compLinearMap (fun _ => labelRepresentative)

/-- Native Schwinger is a plain number-valued function on smears.
Every clause in FieldNodes.Axioms reads compact strictly ordered words.
Define their values by the original point kernel, with empty word 1.
Outside the tested ordered domain no contact prescription is asserted. -/
def S : Schwinger := by
  classical
  exact fun k V f =>
    if k = 0 then 1
    else if TimeOrdered f then
      ∫ x : Fin k → E4, G k x V * ∏ j, f j (x j)
    else 0

#print axioms LinearJets.RadialGaussian.dfinsuppMoment
#print axioms LinearJets.RadialGaussian.rawMomentML
#print axioms LinearJets.RadialGaussian.pointRawML
#print axioms LinearJets.RadialGaussian.classicalSection_right
#print axioms LinearJets.RadialGaussian.G
#print axioms LinearJets.RadialGaussian.S
end RadialGaussian
end LinearJets
