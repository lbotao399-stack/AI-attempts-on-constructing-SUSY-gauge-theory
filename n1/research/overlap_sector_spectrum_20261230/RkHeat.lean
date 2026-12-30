import RkHeatClaim

/-! The heat operator acts trivially on the vacuum subspace. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace SectorRank
variable {Ω K : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem heat_estimate (J : Lp ℂ 2 μ →ₗᵢ[ℂ] K) (Y : K) (D : K →L[ℂ] K)
    (fix : ∀ v, D (J v) = J v) (sym : ∀ x y, ⟪x,D y⟫_ℂ = ⟪D x,y⟫_ℂ) :
    ‖J.toContinuousLinearMap.adjoint Y‖ ^ 2 ≤ ‖D Y‖ ^ 2 := by
  let P := J.toContinuousLinearMap.adjoint
  have eq : P Y = P (D Y) := by
    apply ext_inner_left ℂ
    intro v
    dsimp only [P]
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    change ⟪J v,Y⟫_ℂ = ⟪J v,D Y⟫_ℂ
    rw [sym, fix]
  have hc : ‖P‖ ≤ 1 := by
    dsimp only [P]
    rw [LinearIsometryEquiv.norm_map]
    exact J.norm_toContinuousLinearMap_le
  change ‖P Y‖ ^ 2 ≤ _
  rw [eq]
  exact pow_le_pow_left₀ (norm_nonneg _) ((P.le_opNorm (D Y)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hc)) 2

#print axioms SectorRank.heat_estimate
end SectorRank
