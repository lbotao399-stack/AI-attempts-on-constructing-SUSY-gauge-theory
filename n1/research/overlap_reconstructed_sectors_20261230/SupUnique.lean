import SupClaim
import TwnEnd

/-!
# The smooth supercharge action is unique even without label injectivity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit
namespace ReconstructedSectors
variable {T : Theory}

def recharge (T : Theory) (q : ChargePair T) : Sector T :=
  { whole T with Q := q.1, Qb := q.2 }

theorem charges_unique (h : LabelSpaces T) (f : Fields T)
    {q r : ChargePair T} (a : Charges (chargedTheory T q)) (b : Charges (chargedTheory T r)) :
    q = r := by
  let U : (recharge T q).H ≃ₗᵢ[ℂ] (recharge T r).H := LinearIsometryEquiv.refl ℂ T.H
  have s : Sends (recharge T q) (recharge T r) U := fun _ => rfl
  have z : Fields (recharge T q).theory := { f with }
  have y (α : Fin 2) (v : T.U.smooth) : q.1 α v = r.1 α v ∧ q.2 α v = r.2 α v := by
    have u := sends_charges h z s a b α v v rfl
    exact ⟨Subtype.ext u.1,Subtype.ext u.2⟩
  exact Prod.ext (funext fun α => LinearMap.ext fun v => (y α v).1)
    (funext fun α => LinearMap.ext fun v => (y α v).2)

#print axioms ReconstructedSectors.recharge
#print axioms ReconstructedSectors.charges_unique
end ReconstructedSectors
