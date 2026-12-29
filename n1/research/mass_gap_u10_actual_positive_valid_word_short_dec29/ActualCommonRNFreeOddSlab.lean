import XuGap.ActualCommonRNFreeOddKernel
import XuGap.ActualCommonRNFreeHeatLongTime
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) (Ω:H) (hΩ:‖Ω‖=1)
 (hRank:∀ v:H,S.cut 0 v=⟪Ω,v⟫_ℂ•Ω)
 (O:ContDiffBump actualFreeOddCenter→H→L[ℂ]H)
 (hRead:∀ b:ContDiffBump actualFreeOddCenter,
    tsupport (b.normed volume)⊆actualFreeOddHalfBall→
    ‖O b Ω‖^2=
      ∫ p:Momentum×Momentum,b.normed volume p.1*b.normed volume p.2*actualFreeOddKernel p
        ∂((volume:Measure Momentum).prod volume))
include hΩ hRank hRead in
/-- Select the literal single free reflected odd F·X source before
the lattice scale q is chosen. Both its c>0 and the long-T Eq14
scalar are determined by one and the same free OS slab vector. -/
theorem actualFreeOddSlab_exists:
    ∃ b:ContDiffBump actualFreeOddCenter, tsupport (b.normed volume)⊆actualFreeOddHalfBall ∧
      0<‖O b Ω‖^2 ∧
      Tendsto (fun T:ℕ=>‖S.read (actualPhysicalHeatSymbol (T:ℝ))
        (ContinuousLinearMap.adjoint (O b) (O b Ω))‖^2)
        atTop (𝓝 ((‖O b Ω‖^2)^2)):=by
  obtain ⟨b,hs,_,hb⟩:=actualFreeOddKernel_profile
  have hc:0<‖O b Ω‖^2:=by
    rw [hRead b hs]
    exact (show 0<6/Real.pi^4 by positivity).trans_le hb
  exact ⟨b,hs,hc,actualFreeSlabHeatLongTime S Ω hΩ hRank (O b)⟩
#print axioms XuGap.actualFreeOddSlab_exists
end XuGap
