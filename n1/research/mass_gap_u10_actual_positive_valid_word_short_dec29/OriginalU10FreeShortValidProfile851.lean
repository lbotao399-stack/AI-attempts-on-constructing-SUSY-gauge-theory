import XuGap.OriginalU10FreeFockOddSlab851
import XuGap.OriginalU10ShortValidRead851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
variable {V H:Type} [AddCommGroup V] [Module ℂ V]
 [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) (Ω:H) (hΩ:‖Ω‖=1)
 (ν:Measure Spatial) [SigmaFinite ν] [NoAtoms ν]
 (density:H→(n:ℕ)→(Fin (n+1)→Spatial)→ℝ≥0∞)
 (hMass:∀ v:H,originalU10FreeFockMeasure851 Ω ν density v Set.univ=ENNReal.ofReal (‖v‖^2))
 (hChar:∀ v:H,∀ x:FourMomentum,⟪v,S.U x v⟫_ℂ=
    ∫ p,translationWave x p ∂originalU10FreeFockMeasure851 Ω ν density v)
 (O:ContDiffBump actualFreeOddCenter→H→L[ℂ]H)
 (hKernel:∀ b:ContDiffBump actualFreeOddCenter,
    tsupport (b.normed volume)⊆actualFreeOddHalfBall →
    ‖O b Ω‖^2=
      ∫ p:Momentum×Momentum,b.normed volume p.1*b.normed volume p.2*actualFreeOddKernel p
        ∂((volume:Measure Momentum).prod volume))
 (R:V→ₗ[ℂ]H) (hDense:Dense (↑(LinearMap.range R):Set H))
 (unit:V)(hVac:R unit=Ω)
 (A B:ContDiffBump actualFreeOddCenter→Module.End ℂ V)
 (hRead:∀ b,tsupport (b.normed volume)⊆actualFreeOddHalfBall → ∀ u v,⟪R u,O b (R v)⟫_ℂ=⟪R u,R (A b v)⟫_ℂ)
 (hAdj:∀ b,tsupport (b.normed volume)⊆actualFreeOddHalfBall → ∀ u v,⟪R (A b u),R v⟫_ℂ=⟪R u,R (B b v)⟫_ℂ)
 (heat:ℝ→Module.End ℂ V)
 (hHeat:∀ t:ℝ,0≤t→∀ v:V,S.read (actualPhysicalHeatSymbol t) (R v)=R (heat t v))
 (ε:ℝ) (free:ContDiffBump actualFreeOddCenter→List OriginalU10ShortAtom851→ℂ)
 (hTwo:∀ b,tsupport (b.normed volume)⊆actualFreeOddHalfBall →
   ⟪R (A b unit),R (A b unit)⟫_ℂ=free b originalU10ShortTwoWord851)
 (hFour:∀ b,tsupport (b.normed volume)⊆actualFreeOddHalfBall → ∀ T:ℕ,
   ⟪R (heat (T:ℝ) (B b (A b unit))),R (heat (T:ℝ) (B b (A b unit)))⟫_ℂ=
      free b (originalU10ShortFourWord851 ε (T:ℝ)))
include hΩ hMass hChar hKernel hDense hVac hRead hAdj hHeat hTwo hFour in
/-- Select the same actual free positive profile, derive its two- and
four-field comparison scalars from only the valid original positive
OS canonical slab words (unit, A unit, positive heat B A unit).
No all-list negative-time OS Gram assumption. -/
theorem originalU10FreeShortValidProfile851:
    ∃ b:ContDiffBump actualFreeOddCenter, tsupport (b.normed volume)⊆actualFreeOddHalfBall ∧
      0<(free b originalU10ShortTwoWord851).re ∧
      Tendsto (fun T:ℕ=>(free b (originalU10ShortFourWord851 ε (T:ℝ))).re)
        atTop (𝓝 (((free b originalU10ShortTwoWord851).re)^2)):=by
  obtain ⟨b,hb,hc,hl⟩:=originalU10FreeFockOddSlab851 S Ω hΩ ν density hMass hChar O hKernel
  have h2:=originalU10SlabOSTwo851 R hDense (O b) (A b) (hRead b hb) unit
  rw [hVac,hTwo b hb] at h2
  have h4 (T:ℕ):‖S.read (actualPhysicalHeatSymbol (T:ℝ))
      (ContinuousLinearMap.adjoint (O b) (O b Ω))‖^2=
        (free b (originalU10ShortFourWord851 ε (T:ℝ))).re:=by
    have h:=originalU10SlabOSFour851 R hDense (O b) (A b) (B b) (hRead b hb) (hAdj b hb)
      S heat hHeat unit (T:ℝ) (Nat.cast_nonneg T)
    rw [hVac,hFour b hb T] at h
    exact h
  rw [h2] at hc hl
  simp_rw [h4] at hl
  exact ⟨b,hb,hc,hl⟩
#print axioms originalU10FreeShortValidProfile851
end
end XuGap.NativeSchwartz
