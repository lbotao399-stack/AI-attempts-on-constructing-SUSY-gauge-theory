import SparseRunning.Weight
import SparseRunning.Triangle
import LatticeDag.Split.Charges.Dilation

/-! The length can depend on the selected theory. A frame with the original free limit gives a uniform bound. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory LatticeGap LatticeGap.Xi
open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Action LatticeDag.Decay LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
namespace SparseRunning

def evenSubspace (T : Theory) : Submodule ℂ T.L :=
  T.dim 6 ⊓ LinearMap.ker (T.par - LinearMap.id)

def lengthBound (T : Theory) : ℕ :=
  triangle (Module.finrank ℂ (evenSubspace T))

theorem rank_six {T : Theory} (F : Frame freeM T) : Module.finrank ℂ (T.dim 6) ≤ 6 := by
  rw [(F.J 6 0).finrank_eq]
  change Module.finrank ℂ (EuclideanSpace ℂ (Fin (dimF 6))) ≤ 6
  rw [finrank_euclideanSpace, Fintype.card_fin]
  exact low_bound

theorem uniform {T : Theory} (F : Frame freeM T) : lengthBound T ≤ 21 := by
  letI := FiniteDimensional.of_injective (F.J 6 0).toLinearMap (F.J 6 0).injective
  have h := (Submodule.finrank_mono (show evenSubspace T ≤ T.dim 6 from inf_le_left)).trans
    (rank_six F)
  exact triangle_le h

end SparseRunning

#print axioms SparseRunning.rank_six
#print axioms SparseRunning.uniform
