import XuGap.SegmentIntegral
import XuGap.UnitSeparation

/-!
# Two component tests of the displacement field

Both sites remain distinct throughout the expansion. The current
and the selected point in the angular expansion are fixed when the
dotted argument varies.
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace ComplexConjugate ENNReal Classical

namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable {Ω A B I : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {D : AngularExpansion Ω A B} {P : Separated I V} {S : DottedSpin V WeylPair}
    {K : UnitGradient D S P (H →L[ℂ] H)} {L : FinitePart}
    {x : Spatial} {s one b : V} {u z y : WeylPair} {v : ℂ} {w : Momentum}
    {E W I' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]

theorem spinUnit_expansion (u : WeylPair) :
    u 0 • spinUnit 0 + u 1 • spinUnit 1 = u := by
  ext i
  fin_cases i <;> simp [spinUnit,Pi.single_apply]

end XuGap
