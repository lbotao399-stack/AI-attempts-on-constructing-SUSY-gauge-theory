import SelectedSector.FilteredLift

/-! Average a filtered right inverse without changing its image in
the classical quotient. The raw reflection reverses each product. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap

def rawOps : Ops Raw :=
  ⟨refl,par.toLinearMap,refl_refl,par_par,refl_par,fun _ _ h V => refl_comm h V⟩

structure SymmetricLift (M : Label →ₗ[ℂ] Raw) : Prop extends Lifts M where
  reflection : ∀ μ V, M (lrefl μ V) = refl μ (M V)
  parity : ∀ V, M (lpar V) = par (M V)

theorem lift_symmetric : ∃ M : Label →ₗ[ℂ] Raw, SymmetricLift M := by
  obtain ⟨M,hM⟩ := lift_all
  have hp : ∀ T, Lifts T → Lifts (mean labelOps.p rawOps.p T) := by
    intro T hT
    refine ⟨fun V => ?_, fun n V hV => Submodule.smul_mem _ _
      (add_mem (hT.degree n V hV) (par_dim (hT.degree n _ (lpar_dim hV))))⟩
    have eq := lpar_mk (lpar V) (T (lpar V)) (hT.right _).symm
    rw [lpar_lpar] at eq
    change classicalZero.mkQ ((1/2:ℂ) • (T V + par (T (lpar V)))) = _
    rw [map_smul,map_add,hT.right,← eq,← two_smul ℂ,smul_smul]
    norm_num
  have hr : ∀ μ T, Lifts T → Lifts (mean (labelOps.r μ) (rawOps.r μ) T) := by
    intro μ T hT
    refine ⟨fun V => ?_, fun n V hV => Submodule.smul_mem _ _
      (add_mem (hT.degree n V hV) (refl_dim μ (hT.degree n _ (lrefl_dim μ hV))))⟩
    have eq := lrefl_mk μ (lrefl μ V) (T (lrefl μ V)) (hT.right _).symm
    rw [lrefl_lrefl] at eq
    change classicalZero.mkQ ((1/2:ℂ) • (T V + refl μ (T (lrefl μ V)))) = _
    rw [map_smul,map_add,hT.right,← eq,← two_smul ℂ,smul_smul]
    norm_num
  obtain ⟨T,hT,hr',hp'⟩ := exists_mean labelOps rawOps Lifts hp hr M hM
  exact ⟨T,hT,hr',hp'⟩

#print axioms XuGap.SelectedSector.rawOps
#print axioms XuGap.SelectedSector.SymmetricLift
#print axioms XuGap.SelectedSector.lift_symmetric
end XuGap.SelectedSector
