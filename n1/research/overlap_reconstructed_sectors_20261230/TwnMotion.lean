import TwnGram
import SectorCharge.Formal

/-!
# Spacetime translations, Lorentz transformations and smooth domains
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
namespace ReconstructedSectors
variable {T : Theory}

variable {F G : Sector T} {U : F.H ≃ₗᵢ[ℂ] G.H}

def Moves (F G : Sector T) (U : F.H ≃ₗᵢ[ℂ] G.H) : Prop :=
  ∀ x v, U (F.U.trans x v) = G.U.trans x (U v)

theorem translation (h : LabelSpaces T) (f : Fields F.theory) (g : Fields G.theory)
    (s : Sends F G U) : Moves F G U := by
  intro x v
  refine (packet_dense h f).induction_on (p := fun z =>
    U (F.U.trans x z) = G.U.trans x (U z)) v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  change U (F.U.trans x (vec F X)) = G.U.trans x (U (pkt F X))
  rw [s X,← vec_shift f]
  exact (s (LatticeDag.Sectors.shift T x X)).trans (vec_shift g x X)

theorem lorentz (h : LabelSpaces T) (f : Fields F.theory)
    (r : Relativity F.theory) (t : Relativity G.theory) (s : Sends F G U) (A : SL2) (v : F.H) :
    U (F.U.lor A v) = G.U.lor A (U v) := by
  refine (packet_dense h f).induction_on (p := fun z =>
    U (F.U.lor A z) = G.U.lor A (U z)) v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  change U (F.U.lor A (pkt F X)) = G.U.lor A (U (pkt F X))
  rw [s X]
  have e := s (SectorCharge.turnC T A X)
  unfold pkt at e
  rw [SectorCharge.turnC_vec r, SectorCharge.turnC_vec t] at e
  exact e

theorem smooth_of_moves (m : Moves F G U) {v : F.H} (d : v ∈ F.U.smooth) :
    U v ∈ G.U.smooth := by
  have c : ContDiff ℝ ∞ (fun x => F.U.trans x v) := d
  let W := U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  change ContDiff ℝ ∞ (fun x => G.U.trans x (U v))
  have e : (fun x => G.U.trans x (U v)) = W ∘ (fun x => F.U.trans x v) :=
    funext fun x => (m x v).symm
  rw [e]
  exact W.contDiff.comp c

theorem smooth_iff (m : Moves F G U) (v : F.H) :
    U v ∈ G.U.smooth ↔ v ∈ F.U.smooth := by
  have b : Moves G F U.symm := by
    intro x w
    apply U.injective
    rw [U.apply_symm_apply,m x,U.apply_symm_apply]
  exact ⟨fun h => by simpa using smooth_of_moves b h, smooth_of_moves m⟩

#print axioms ReconstructedSectors.Moves
#print axioms ReconstructedSectors.translation
#print axioms ReconstructedSectors.lorentz
#print axioms ReconstructedSectors.smooth_of_moves
#print axioms ReconstructedSectors.smooth_iff
end ReconstructedSectors
