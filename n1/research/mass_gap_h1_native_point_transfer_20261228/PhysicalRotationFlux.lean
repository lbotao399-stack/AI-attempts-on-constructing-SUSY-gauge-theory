import D4Bridge.SpinNormalization

/-! Evaluate the spin contraction on a supplied stress tensor, then specialize it to the physical FZ tensor with its translation normalization. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}
    {V τ : Type} [AddCommGroup V] [Module ℂ V] (F : PointMultiplet S V τ)
variable {κ : ℝ}
variable {T W : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]
    (D₀ : RotationTests T) (φ : T →ₗ[ℂ] V →ₗ[ℂ] W)
def stressRow (U : SpinStress V) (i : Fin 2) : W :=
  (φ (D₀.ξ₁ i (D₀.df 1)) (U (i,0) (0,0)) - φ (D₀.ξ₁ i (D₀.df 0)) (U (i,0) (1,0))) -
  (φ (D₀.ξ₁ i (D₀.pf 1)) (U (i,0) (0,1)) - φ (D₀.ξ₁ i (D₀.pf 0)) (U (i,0) (1,1))) +
  (φ (D₀.ξ₂ i (D₀.df 1)) (U (0,0) (i,1)) - φ (D₀.ξ₂ i (D₀.df 0)) (U (1,0) (i,1))) -
  (φ (D₀.ξ₂ i (D₀.pf 1)) (U (i,1) (0,1)) - φ (D₀.ξ₂ i (D₀.pf 0)) (U (i,1) (1,1)))

def spinStressFlux (U : SpinStress V) := stressRow D₀ φ U 0 + stressRow D₀ φ U 1

theorem physical_row (hk : κ ≠ 0) (i : Fin 2) :
    (Complex.I*κ) • stressRow D₀ φ (fzStress F κ) i = F.fields.fluxRow D₀ φ i := by
  simp only [stressRow,smul_add,smul_sub,← map_smul,current_pp F hk,current_pm F hk,
    current_mm F hk,RotationFields.fluxRow]

theorem physical_flux (hk : κ ≠ 0) :
    (Complex.I*κ) • spinStressFlux D₀ φ (fzStress F κ) = F.fields.flux D₀ φ := by
  rw [spinStressFlux,smul_add,physical_row F D₀ φ hk,physical_row F D₀ φ hk]
  rfl

#print axioms XuGap.NativeSchwartz.stressRow
#print axioms XuGap.NativeSchwartz.spinStressFlux
#print axioms XuGap.NativeSchwartz.physical_row
#print axioms XuGap.NativeSchwartz.physical_flux
end XuGap.NativeSchwartz
