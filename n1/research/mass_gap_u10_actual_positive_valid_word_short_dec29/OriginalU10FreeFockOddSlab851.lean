import XuGap.OriginalU10FreeFockSNAG851
import XuGap.OriginalU10FreeRankOne851
import XuGap.ActualCommonRNFreeOddSlab
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) (Ω:H) (hΩ:‖Ω‖=1)
 (ν:Measure Spatial) [SigmaFinite ν] [NoAtoms ν]
 (density:H→(n:ℕ)→(Fin (n+1)→Spatial)→ℝ≥0∞)
 (hMass:∀ v:H,originalU10FreeFockMeasure851 Ω ν density v Set.univ=ENNReal.ofReal (‖v‖^2))
 (hChar:∀ v:H,∀ x:FourMomentum,⟪v,S.U x v⟫_ℂ=
    ∫ p,translationWave x p ∂originalU10FreeFockMeasure851 Ω ν density v)
 (O:ContDiffBump actualFreeOddCenter→H→L[ℂ]H)
 (hRead:∀ b:ContDiffBump actualFreeOddCenter,
    tsupport (b.normed volume)⊆actualFreeOddHalfBall→
    ‖O b Ω‖^2=
      ∫ p:Momentum×Momentum,b.normed volume p.1*b.normed volume p.2*actualFreeOddKernel p
        ∂((volume:Measure Momentum).prod volume))
include hΩ hMass hChar hRead in
/-- One actual free Fock translation characteristic, reflected odd slab
kernel, and vacuum fix the positive c and all long-time heat reads.
No independently supplied free ground rank or normalization. -/
theorem originalU10FreeFockOddSlab851:
    ∃ b:ContDiffBump actualFreeOddCenter, tsupport (b.normed volume)⊆actualFreeOddHalfBall ∧
      0<‖O b Ω‖^2 ∧
      Tendsto (fun T:ℕ=>‖S.read (actualPhysicalHeatSymbol (T:ℝ))
        (ContinuousLinearMap.adjoint (O b) (O b Ω))‖^2)
        atTop (𝓝 ((‖O b Ω‖^2)^2)):=by
  have hs:=originalU10FreeFockSpectrum851 S Ω ν density hMass hChar
  have hRank:=originalU10FreeFockRankOne851 S Ω hΩ ν density hs
  exact actualFreeOddSlab_exists S Ω hΩ hRank O hRead
#print axioms originalU10FreeFockOddSlab851
end
end XuGap.NativeSchwartz
