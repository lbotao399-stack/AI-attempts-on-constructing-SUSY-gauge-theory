import XuGap.ActualU2NativeRawOccupiedIdentity
import XuGap.ActualU2FinitePairWickInverse
import XuGap.ActualU2PairWordDeletion
namespace XuGap.ActualU2NativeCenteredIdentity
noncomputable section
open scoped Matrix BigOperators
open CliffordAlgebra
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2NativeParticleHole
open ActualU2PairParticleHole ActualU2PhysicalTopFunctional ActualU2NativeTopOrientation ActualU2TopReferenceVacuum
open ActualU2NativeQuaternionicBasis ActualU2QuaternionicBasis ActualU2NativeOccupiedWedge
open ActualU2NativeRawOccupiedIdentity ActualU2PairWardTransfer ActualU2GaussianIntegralRead ActualU2OccupiedFunctionalWard
open ActualU2PairedTopRecursion ActualU2ActualParticleHoleWick ActualU2LinearParticleHole ActualU2FieldExteriorRepresentation
open ActualU2CenteredWickInverse ActualU2FinitePairWick ActualU2FinitePairWickInverse
variable {p:ℕ}
def unflattenPair (p:ℕ):PVec p→ₗ[ℂ](Fin (p*2)→ℂ) where
  toFun v i:=v (finProdFinEquiv.symm i)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
theorem flatten_unflatten (p:ℕ):(flattenToPair p).comp (unflattenPair p)=LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext i
  change v (finProdFinEquiv.symm (finProdFinEquiv i))=v i
  rw [Equiv.symm_apply_apply]
theorem exterior_flatten_unflatten (x:PFock p):
    ExteriorAlgebra.map (flattenToPair p) (ExteriorAlgebra.map (unflattenPair p) x)=x := by
  have hh:=congrArg (fun F=>F x) (ExteriorAlgebra.map_comp_map (unflattenPair p) (flattenToPair p))
  rw [flatten_unflatten,ExteriorAlgebra.map_id] at hh
  exact hh
variable {n:ℕ} [NeZero n]
/-- Undivided original Gaussian read on the native paired exterior word algebra.
The only coordinate change is the already proved even origin permutation. -/
def nativeRawGaussian (U:Config n) (x:PFock (pairCount n)):ℂ :=
  gaussianIntegralAt (nativeFlatMatrix (charge*overlap U)) (pairCount n)
    (ExteriorAlgebra.map (unflattenPair (pairCount n)) x)
/-- The inverse native auxiliary contact contraction, at all ranks, on the original raw Gaussian read. -/
def nativeCenteredGaussian (U:Config n) (x:PFock (pairCount n)):ℂ :=
  nativeRawGaussian U (finiteInversePairWick (nativeContactPairs (nativePlus n)) x)
theorem native_raw_gaussian_read (g:Geometry) [NeZero g.n] (β:ℝ) (U:Config g.n)
    (h:gaugeDensity β U≠0) (L:List (Euc g.n×Euc g.n)) (hL:GoodPairs nativeAntiunitary (occupiedRange U) L)
    (x:PFock (pairCount g.n)):
    nativeRawGaussian U x=rawFunctional (nativePlus g.n) (pairedPlusEquiv (nativePlus g.n) (nativePlusEquiv g.n))
      (pairWedge (pairedColumns L)) x := by
  unfold nativeRawGaussian
  rw [←native_raw_occupied_equals_gaussian g β U h L hL]
  simp only [rawFunctionalFlat,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  rw [exterior_flatten_unflatten]
theorem native_centered_gaussian_read (g:Geometry) [NeZero g.n] (β:ℝ) (U:Config g.n)
    (h:gaugeDensity β U≠0) (L:List (Euc g.n×Euc g.n)) (hL:GoodPairs nativeAntiunitary (occupiedRange U) L)
    (x:PFock (pairCount g.n)):
    nativeCenteredGaussian U x=
      pairedReferenceBra (nativePlus g.n) (pairedPlusEquiv (nativePlus g.n) (nativePlusEquiv g.n))
        (xExterior (nativePlus g.n) (reverse x) (pairWedge (pairedColumns L))) := by
  unfold nativeCenteredGaussian
  rw [native_raw_gaussian_read g β U h L hL,←centered_contact_inverse_pairs]
  simp only [rawFunctional]
  exact (centered_wick_inverse_all_degrees (nativePlus g.n) (pairedPlusEquiv (nativePlus g.n) (nativePlusEquiv g.n)) x (pairWedge (pairedColumns L))).symm
#print axioms flatten_unflatten
#print axioms exterior_flatten_unflatten
#print axioms native_raw_gaussian_read
#print axioms native_centered_gaussian_read
end
end XuGap.ActualU2NativeCenteredIdentity
