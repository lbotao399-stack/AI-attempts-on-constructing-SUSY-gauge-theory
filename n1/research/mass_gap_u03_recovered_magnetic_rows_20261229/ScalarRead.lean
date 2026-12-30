import Recovered.Residuals

/-! Identify the common coefficient with the neutral scalar in four dimensions. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {G E D Y I J α : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [AddCommGroup Y] [Module ℂ Y] {l : Filter α}
    {P : Separated I E} {Q : Separated J D}
    {M : MovingProbes P l} {N : MovingProbes Q l}
    {R : NeutralRing G E D Y} {m : E →ₗ[ℂ] ℂ} {ξ : ℂ}
    {S : MagneticScales} {F : Boxes S} {B : ℕ → ℕ} {z₀ : SectorLimits F B}
    {R₀ : ℕ → ℝ} {P₀ : ∀ k, 0 < R₀ k} (Z : ShellSelection P₀ z₀)
    (H : Holding z₀) (p : PatchChoice)


variable (C : Residuals R M N m ξ z₀)
include H C in
omit [FiniteDimensional ℂ D] in
theorem mean_error (g : G) :
    Tendsto (fun r => m (R.act g (C.contact r))) l (𝓝 ((amplitude Z p:ℂ) - ξ)) := by
  have h := M.unique (C.common g) (C.rotated g)
  have a := (m.continuous_of_finiteDimensional.tendsto _).comp h
  have b : Tendsto (fun r => m (C.field g r)) l (𝓝 ((amplitude Z p:ℂ) - ξ)) := by
    have c : Tendsto (fun _ : α => (amplitude Z p:ℂ) - ξ) l
        (𝓝 ((amplitude Z p:ℂ) - ξ)) := tendsto_const_nhds
    simpa only [sub_sub_cancel,sub_zero] using c.sub (periodic_error Z H p C g)
  simpa only [Function.comp_def,map_sub,map_zero,sub_sub_cancel,sub_zero] using b.sub a

variable [l.NeBot] [MeasurableMul G] [NormedSpace ℝ E] [NormedSpace ℝ D]

include H C in
theorem scalar_read : (amplitude Z p:ℂ) = ξ :=
  sub_eq_zero.mp (R.local_constant (closed_error C) (mean_error Z H p C)
    (periodic_variation C.shells))

#print axioms XuGap.MagneticGrid.Recovered.mean_error
#print axioms XuGap.MagneticGrid.Recovered.scalar_read

end XuGap.MagneticGrid.Recovered
end
