import PhysicalSelection.SlabObservations
import XuGap.OriginalU10FreeShortValidProfile851

/-! Choose the free profile first. The physical experiment uses the
identical bump and interval in the two- and four-field tests. -/
noncomputable section
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ENNReal
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 4800000
set_option maxRecDepth 6000

variable {V H : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ν : Measure Spatial} [SigmaFinite ν] [NoAtoms ν]

structure FreeSlabData (V H : Type) [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ν : Measure Spatial) [SigmaFinite ν] [NoAtoms ν] where
  S : JointSpectrum H
  Ω : H
  hΩ : ‖Ω‖=1
  density : H→(n:ℕ)→(Fin (n+1)→Spatial)→ℝ≥0∞
  hMass : ∀ v:H,originalU10FreeFockMeasure851 Ω ν density v Set.univ=ENNReal.ofReal (‖v‖^2)
  hChar : ∀ v:H,∀ x:FourMomentum,⟪v,S.U x v⟫_ℂ=
      ∫ p,translationWave x p ∂originalU10FreeFockMeasure851 Ω ν density v
  O : ContDiffBump actualFreeOddCenter→H→L[ℂ]H
  hKernel : ∀ b:ContDiffBump actualFreeOddCenter,
      tsupport (b.normed volume)⊆actualFreeOddHalfBall →
      ‖O b Ω‖^2=
        ∫ p:Momentum×Momentum,b.normed volume p.1*b.normed volume p.2*actualFreeOddKernel p
          ∂((volume:Measure Momentum).prod volume)
  R : V→ₗ[ℂ]H
  hDense : Dense (↑(LinearMap.range R):Set H)
  unit : V
  hVac : R unit=Ω
  A : ContDiffBump actualFreeOddCenter→Module.End ℂ V
  B : ContDiffBump actualFreeOddCenter→Module.End ℂ V
  hRead : ∀ b,tsupport (b.normed volume)⊆actualFreeOddHalfBall → ∀ u v,⟪R u,O b (R v)⟫_ℂ=⟪R u,R (A b v)⟫_ℂ
  hAdj : ∀ b,tsupport (b.normed volume)⊆actualFreeOddHalfBall → ∀ u v,⟪R (A b u),R v⟫_ℂ=⟪R u,R (B b v)⟫_ℂ
  heat : ℝ→Module.End ℂ V
  hHeat : ∀ t:ℝ,0≤t→∀ v:V,S.read (actualPhysicalHeatSymbol t) (R v)=R (heat t v)
  ε : ℝ
  free : ContDiffBump actualFreeOddCenter→List OriginalU10ShortAtom851→ℂ
  hTwo : ∀ b,tsupport (b.normed volume)⊆actualFreeOddHalfBall →
     ⟪R (A b unit),R (A b unit)⟫_ℂ=free b originalU10ShortTwoWord851
  hFour : ∀ b,tsupport (b.normed volume)⊆actualFreeOddHalfBall → ∀ T:ℕ,
     ⟪R (heat (T:ℝ) (B b (A b unit))),R (heat (T:ℝ) (B b (A b unit)))⟫_ℂ=
        free b (originalU10ShortFourWord851 ε (T:ℝ))

variable (A : FreeSlabData V H ν)

theorem FreeSlabData.choose :
    ∃ b : ContDiffBump actualFreeOddCenter, tsupport (b.normed volume) ⊆ actualFreeOddHalfBall ∧
      0 < (A.free b originalU10ShortTwoWord851).re ∧
      Tendsto (fun T : ℕ => (A.free b (originalU10ShortFourWord851 A.ε (T:ℝ))).re)
        atTop (𝓝 (((A.free b originalU10ShortTwoWord851).re)^2)) :=
  originalU10FreeShortValidProfile851 A.S A.Ω A.hΩ ν A.density A.hMass A.hChar A.O A.hKernel
    A.R A.hDense A.unit A.hVac A.A A.B A.hRead A.hAdj A.heat A.hHeat A.ε A.free A.hTwo A.hFour

variable {K W X Y I J G Λ : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    [Group G] [TopologicalSpace G] [Encodable I] [Encodable J] {S : JointSpectrum K}
    {F : ContinuumFields S.resolution (Bool × W)} [MeasurableSpace Λ]
    {p : Set Λ → K →L[ℂ] K} (P : ActualCentralPVM (F := F) p)
    (D : PhysicalCatalogue F p I J G)
    (M : Bool × W → OriginalU06HeatFamily851 S)
    (hM : ∀ i f, (F.smear i f).act = originalU06ActualSmear851 (M i) f)
    (h0 : S.cut 0 F.vacuum = F.vacuum)

include A P D hM h0 in
theorem FreeSlabData.observations
    (physical : ∀ b : ContDiffBump actualFreeOddCenter,
      tsupport (b.normed volume) ⊆ actualFreeOddHalfBall →
      ∃ U : ObservedSlabs W, U.ε = A.ε ∧ Nonempty (SlabObservations F M U (A.free b) X Y)) :
    ∃ U : ObservedSlabs W, Nonempty (SlabLimits F p (U.op M)) := by
  obtain ⟨b,hb,hpos,hl⟩ := A.choose
  obtain ⟨U,he,⟨x⟩⟩ := physical b hb
  rw [← he] at hl
  exact ⟨U,⟨x.limits P D hM h0 hpos hl⟩⟩

#print axioms XuGap.NativeSchwartz.FreeSlabData
#print axioms XuGap.NativeSchwartz.FreeSlabData.choose
#print axioms XuGap.NativeSchwartz.FreeSlabData.observations
end XuGap.NativeSchwartz
