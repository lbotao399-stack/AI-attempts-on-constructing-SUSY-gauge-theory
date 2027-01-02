import ExactContacts.EvenPatch
import ExactContacts.EvenComparison
import KernelIdentification
import Regularity.Projection

/-!
# The physical overlap projection and its common smooth limit

The finite subspace is defined directly from the matrix kernel.
The reference subspace is identified by the two regularity proofs.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Module
open XuGap.MagneticGrid (Selection Fields)
open scoped Matrix.L2OpNorm
variable {s : Selection} {B C : ℝ} {U : Config n}

open XuGap.MagneticKernel (smoothKernel cellMode)
open XuGap.NativeGridCells947 (unitMeasure)

def slotLift (n : ℕ) [NeZero n] : (Slot n → ℂ) →ₗ[ℂ] CellSpace :=
  (cellLift n).toLinearMap.comp (flatten n).symm.toLinearMap

theorem lift_inner (v w : Slot n → ℂ) :
    ⟪slotLift n v,slotLift n w⟫_ℂ = star v ⬝ᵥ w := by
  change ⟪cellLift n ((flatten n).symm v),cellLift n ((flatten n).symm w)⟫_ℂ = _
  rw [(cellLift n).inner_map_map,flatten_inner,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

def actualModes (U : Config n) :=
  (LinearMap.ker (Magnetic.overlap U).mulVecLin).map (slotLift n)

instance finite_actualModes (U : Config n) : FiniteDimensional ℂ (actualModes U) := by
  unfold actualModes
  infer_instance

theorem actual_subspace (d : ColumnControl s C (fineOccupied (seam U) 1)) :
    actualModes U = modeSpace (fineOccupied (seam U) 1) := by
  rw [actualModes,← kernel_map d,← Submodule.map_comp,modeSpace]
  exact congrArg (fun f => Submodule.map f (missing (fineOccupied (seam U) 1)))
    (LinearMap.ext fun u => by
      change cellLift n ((flatten n).symm (flatten n u)) = cellLift n u
      rw [LinearEquiv.symm_apply_apply])

theorem projection_on (d : ColumnControl s C (fineOccupied (seam U) 1)) :
    planeProj (actualModes U) = modeProjection (fineOccupied (seam U) 1) := by
  unfold modeProjection
  congr 1
  exact actual_subspace d

theorem common_modes (s : Selection) :
    LinearMap.range (cellMode s.ε) = Regularity.weakSpace s.ε ∧
    finrank ℂ (smoothKernel s.ε) = 4 ∧
    (∀ x : CellSpace, limitingProjection s x = x ↔
      ∃! f, Regularity.Test f ∧ XuGap.MagneticGrid.harmonic s.ε f ∧ f =ᵐ[unitMeasure] x) := by
  refine ⟨(XuGap.MagneticKernel.mode_range s).trans (Regularity.projection_weak s),
    (XuGap.MagneticKernel.smooth_four s).2,fun x => ?_⟩
  exact fixed_iff.symm.trans (Regularity.projection_regular s x)

end ExactContacts.Marked
