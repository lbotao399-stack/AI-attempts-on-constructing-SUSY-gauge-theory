import SectorGap.JetColor
import SectorGap.JetRows

/-!
# Gauge equivariance on the classical quotient

Stability of the kernel is tested on all smooth gauge potentials
and gluino fields. No classical equations of motion are used.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry XuGap.ActualFiniteSU2OverlapU01
open SectorGap.LocalOrder.Quartic (rotated)
open scoped ContDiff
namespace SectorGap.LocalOrder.Jets

variable (u : SU2) (Φ : Smooth)

theorem rotated_curv (ρ σ : Fin 4) : (rotatedField u Φ).curvature ρ σ =
    fun x => frame u (Φ.curvature ρ σ x) := by
  funext x
  rw [Smooth.curvature,rotated_pot,rotated_pot,frame_partial u _ (pot_smooth Φ _),
    frame_partial u _ (pot_smooth Φ _),frame_cross,Smooth.curvature,map_add,map_sub]

theorem rotated_covs (ds : List (Fin 4)) {v : Field} (h : ContDiff ℝ ∞ v) :
    (rotatedField u Φ).covs ds (fun x => frame u (v x)) =
      fun x => frame u (Φ.covs ds v x) := by
  induction ds with
  | nil => rfl
  | cons μ ds ih =>
    change (rotatedField u Φ).cov μ ((rotatedField u Φ).covs ds _) =
      fun x => frame u (Φ.cov μ (Φ.covs ds v) x)
    rw [ih]
    funext x
    rw [Smooth.cov,rotated_pot,frame_partial u _ (covs_smooth Φ _ h),frame_cross,
      Smooth.cov,map_add]

theorem rotated_factor (p : Factor) :
    Φ.value (turn u (letter p)) = (rotatedField u Φ).factor p := by
  have s (q) : Φ.value (FreeAlgebra.ι ℂ q) = Φ.factor q := FreeAlgebra.lift_ι_apply _ _
  rw [letter,Wick.turned,map_sum]
  simp only [map_smul,s]
  rcases p with ⟨⟨ds,ρ,σ⟩|⟨ds,α⟩,a⟩
  · simp only [Smooth.factor,rotated_curv,rotated_covs u Φ ds (curvature_smooth Φ ρ σ),
      frame_apply,map_sum,map_mul,Algebra.smul_def]
  change (∑ b, rotated u a b • ExteriorAlgebra.ι ℂ
      (fun k => Φ.covs ds (Φ.ψ k α) 0 b)) = ExteriorAlgebra.ι ℂ
        (fun k => (rotatedField u Φ).covs ds (fun x => frame u (Φ.ψ k α x)) 0 a)
  simp only [← map_smul,← map_sum]
  congr 1
  funext k
  simp only [rotated_covs u Φ ds (Φ.ψ_smooth _ _),frame_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]

theorem rotated_value (P : Raw) : Φ.value (turn u P) = (rotatedField u Φ).value P := by
  induction P using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  | grade1 p => rw [rotated_factor]; exact (FreeAlgebra.lift_ι_apply _ _).symm
  | mul P Q a b => rw [map_mul,map_mul,a,b,map_mul]
  | add P Q a b => rw [map_add,map_add,a,b,map_add]

theorem turn_zero {P : Raw} (h : P ∈ classicalZero) : turn u P ∈ classicalZero :=
  mem_zero.mpr fun Ψ => by rw [rotated_value,mem_zero.mp h]

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.rotated_curv
#print axioms SectorGap.LocalOrder.Jets.rotated_covs
#print axioms SectorGap.LocalOrder.Jets.rotated_factor
#print axioms SectorGap.LocalOrder.Jets.rotated_value
#print axioms SectorGap.LocalOrder.Jets.turn_zero
