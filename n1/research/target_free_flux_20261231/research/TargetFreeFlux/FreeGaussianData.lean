import TargetFreeFlux.FreeGaussianPoint
import Mathlib.LinearAlgebra.Multilinear.DFinsupp

/-! Universal finitely supported multilinear extension of the free Gaussian
Wick point moment (from `packet153/u10-radial-producer/FreeGaussianData.lean`),
together with `basisRaw` and `coefficient_basisRaw` (the two monoid-basis
helpers referenced via the unpublished `FreeSlotMomentDescent` import in
`ActualFreeWickKernelBind432.lean`). -/

noncomputable section
open scoped BigOperators
open MeasureTheory
open LatticeGap GoT
namespace LinearJets
namespace RadialGaussian

instance : DecidableEq (FreeMonoid Factor) :=
  inferInstanceAs (DecidableEq (List Factor))

/-- Multilinear extension of the Wick word kernel. -/
def dfinsuppMoment {k : ℕ} (x : Fin k → R4) :
    MultilinearMap ℂ (fun _ : Fin k => Π₀ _ : FreeMonoid Factor, ℂ) ℂ :=
  MultilinearMap.fromDFinsuppEquiv (fun _ : Fin k => FreeMonoid Factor) ℂ
    (fun w => MultilinearMap.mkPiRing ℂ (Fin k) (wickWord x w))

def monoidAlgebraCoeffLinear :
    MonoidAlgebra ℂ (FreeMonoid Factor) →ₗ[ℂ] (FreeMonoid Factor →₀ ℂ) where
  toFun := MonoidAlgebra.coeff
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coefficients : Raw →ₗ[ℂ] (Π₀ _ : FreeMonoid Factor, ℂ) :=
  (finsuppLequivDFinsupp ℂ).toLinearMap.comp
    (monoidAlgebraCoeffLinear.comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap)

def rawMomentML {k : ℕ} (x : Fin k → R4) :
    MultilinearMap ℂ (fun _ : Fin k => Raw) ℂ :=
  (dfinsuppMoment x).compLinearMap (fun _ => coefficients)

/-- Actual Wick point multilinear map on full radial raw fields. -/
def pointRawML {k : ℕ} (x : Fin k → E4) :
    MultilinearMap ℂ (fun _ : Fin k => Raw) ℂ :=
  (rawMomentML (fun i => oldCoords (x i))).compLinearMap
    (fun _ => RadialRaw.expand.toLinearMap)

/-- Monoid basis element of `Raw` (reconstructed from `ActualFreeWickKernelBind432.lean`,
replacing the unpublished `FreeSlotMomentDescent` import). -/
def basisRaw (w : FreeMonoid Factor) : Raw :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.of ℂ (FreeMonoid Factor) w)

theorem coefficient_basisRaw (w : FreeMonoid Factor) :
    coefficients (basisRaw w) = DFinsupp.single (β := fun _ : FreeMonoid Factor => ℂ) w (1 : ℂ) := by
  ext u
  simp [coefficients, basisRaw, monoidAlgebraCoeffLinear, MonoidAlgebra.of_apply,
    finsuppLequivDFinsupp, DFinsupp.single_apply]

end RadialGaussian
end LinearJets
