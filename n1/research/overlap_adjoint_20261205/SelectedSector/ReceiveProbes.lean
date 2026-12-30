import SelectedSector.CompactTracking
import SelectedSector.LabelLimits

/-! The source readings are formed from ordinary labels on the original
common representation. The target is an arbitrary faithful sector
using precisely the selected field family. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open scoped CompactlySupported
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : JointSpectrum H} {B : ℕ → H →L[ℂ] H} {v : ℕ → K} {r : ℕ → ℕ → ℕ}
    {hMem : ∀ f : C_c(FourMomentum,ℝ), S.read (actualCompactRealSymbol f) ∈ closure (range B)}
    {C : ActualRNClosureSpectrum S B v r hMem}
open NativeSchwartz
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    {F : ContinuumFields S.resolution (Bool × W)}
    {M : Bool × W → OriginalU06HeatFamily851 S}
    {U : Raw C.spectrum W L}
    {hGen : IsTranslationGenerator S 0 (F.susy.P 0)}
    (h : Links C U M hGen)
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector C.spectrum L (Bool × W)}
    (N : Laws J Z.fields) (e : Z.fields = U.fields)

variable {σ : ℝ} (hσ : 0 < σ)
include h e in
theorem Links.origin_track (u : N.Space Z) :
    Tracks C (originProbe F (N.equiv Z u) hσ) ((N.chart Z).full u) := by
  refine ⟨originProbe Z.fields (N.equiv Z u) hσ,
    fun n => ⟨fun j => ?_,N.origin_limit hσ u n⟩⟩
  have eq := h.origin (N.equiv Z u) hσ n j
  rw [←e] at eq
  exact eq

include h e in
theorem Links.ordered_track (u w : N.Space Z) (x y : Spatial) (d : ℝ)
    {φ : ContDiffBump (0:ℝ)} (hs : 6*(σ+φ.rOut) < ‖d • y - d • x‖) :
    Tracks C (orderedProbe F (N.equiv Z u) (N.equiv Z w) (d • x) (d • y) hσ)
      ((N.chart Z).linePair physicalUnit x y u w d) := by
  have t : Translates C.spectrum Z.fields := e.symm ▸ U.translates
  refine ⟨orderedProbe Z.fields (N.equiv Z u) (N.equiv Z w) (d • x) (d • y) hσ,
    fun n => ⟨fun j => ?_,N.ordered_limit hσ t u w x y d φ hs n⟩⟩
  have eq := h.ordered (N.equiv Z u) (N.equiv Z w) (d • x) (d • y) hσ n j
  rw [←e] at eq
  exact eq

#print axioms XuGap.SelectedSector.Links.origin_track
#print axioms XuGap.SelectedSector.Links.ordered_track
end XuGap.SelectedSector
