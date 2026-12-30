import RkHeatClaim

/-! Identify each measurable sector coefficient with the projected two-field vector. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace SectorRank
variable {Ω K : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {J : Lp ℂ 2 μ →ₗᵢ[ℂ] K} {Y : K} {f : Ω → ℂ}

theorem central_representative (h : CentralTests J Y f) :
    f =ᵐ[μ] (J.toContinuousLinearMap.adjoint Y : Lp ℂ 2 μ) := by
  let g := J.toContinuousLinearMap.adjoint Y
  have hg : Integrable (fun ω => g ω) μ := (Lp.memLp g).integrable (by norm_num)
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ h.1 hg
  intro s hs _
  rw [h.2 s hs, ← L2.inner_indicatorConstLp_one hs (measure_ne_top μ s) g]
  exact (ContinuousLinearMap.adjoint_inner_right J.toContinuousLinearMap _ Y).symm

theorem projected_moment (h : CentralTests J Y f) :
    Integrable (fun ω => ‖f ω‖ ^ 2) μ ∧
    (∫ ω, ‖f ω‖ ^ 2 ∂μ) = ‖J.toContinuousLinearMap.adjoint Y‖ ^ 2 := by
  let g := J.toContinuousLinearMap.adjoint Y
  have eq : (fun ω => ‖f ω‖ ^ 2) =ᵐ[μ] (fun ω => RCLike.re ⟪g ω,g ω⟫_ℂ) := by
    filter_upwards [central_representative h] with ω hω
    rw [inner_self_eq_norm_sq, hω]
  have i := L2.integrable_inner (𝕜 := ℂ) g g
  refine ⟨i.re.congr eq.symm,?_⟩
  rw [integral_congr_ae eq, integral_re i, ← L2.inner_def, inner_self_eq_norm_sq]

#print axioms SectorRank.central_representative
#print axioms SectorRank.projected_moment
end SectorRank
