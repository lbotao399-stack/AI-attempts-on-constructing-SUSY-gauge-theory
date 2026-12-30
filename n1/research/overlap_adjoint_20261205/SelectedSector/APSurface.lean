import SelectedSector.PairExperiment
import SelectedSector.SignedSurface

/-! Every ordered finite test uses the same Euclidean jet table.
Both implications use the scalar test with its original clock order. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2300000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [CompleteSpace H]
variable {V₀ : Type} [AddCommGroup V₀] [Module ℂ V₀] {D₀ : Variations S V₀}
    {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    (R : Primary D₀ W L J) [Countable J]

variable {Period Cutoff : Type*} {p : Filter Period} {c : Period → Filter Cutoff}
    (A : Schedule p c) (T : Period → Cutoff → Table W)
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} (J₀ : Current Q bar s)
variable {α : Type} {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : AngleModes ρ G E) (O : WilsonTable E W)
    (X : SpinSlots 1 5 →ₗ[ℂ] W)

def Primary.finiteTests : EnergyTests R.fields :=
  fun x q _ w => FiniteTail R.fields (refinePeriod p) (refineCut c)
    (R.continued (R.samples A T)) R.roster x q w

theorem Primary.surface_iff [p.NeBot] [∀ d, (c d).NeBot]
    (u : SlabLimits R.M R.Ω p c (R.samples A T)) :
    SignedSurface R.fields J₀ X U O (R.finiteTests A T) ↔
    SignedSurface R.fields J₀ X U O (commonTests R.fields) := by
  constructor
  · exact fun h => h.change (fun _ _ _ _ e => (R.lattice_iff A (R.ap A T) u e).mp)
  · exact fun h => h.change (fun _ _ _ _ e => (R.lattice_iff A (R.ap A T) u e).mpr)

#print axioms XuGap.SelectedSector.Primary.finiteTests
#print axioms XuGap.SelectedSector.Primary.surface_iff
end XuGap.SelectedSector
