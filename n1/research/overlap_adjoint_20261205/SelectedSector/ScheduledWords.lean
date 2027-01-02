import SelectedSector.LatticeLetter
import SelectedSector.PhysicalSchedule
import SelectedSector.ContinuedWords
import SelectedSector.SlabFormula

/-! The same fitted regulator, denominator and finite expansion are
used in every word. In particular the scalar estimates have no
post-limit choice of observation or state. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [CompleteSpace H]
variable {V₀ : Type} [AddCommGroup V₀] [Module ℂ V₀] {D₀ : Variations S V₀}
    {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    (R : Primary D₀ W L J) [Countable J]
variable {D K : Type*} {p : Filter D} {c : D → Filter K}
    (A : Schedule p c) (B : ∀ d t, Alphabet R.fields (A.stage d t))

def Primary.lattice (d : D) (t : K) (l : List (Insert (Bool × W))) : ℂ :=
  (B d t).read (l.map R.mark)

open ActualFiniteSU2OverlapU01 in
theorem Primary.lattice_lift (d : D) (t : K) (w : List (Insert (Bool × W)))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : Ω → (A.stage d t).reference.gaugeConfig} (hl : Measurable l)
    (hp : Measure.map l μ = linkMeasure (A.stage d t).reference.geometry.n) :
    Integrable (fun ω => compoundAt (A.stage d t) ((B d t).expand (w.map R.mark)) (l ω)) μ ∧
    (∫ ω, compoundAt (A.stage d t) ((B d t).expand (w.map R.mark)) (l ω) ∂μ) =
      R.lattice A B d t w :=
  (B d t).lift hl hp _

variable (u : SlabLimits R.M R.Ω p c (R.lattice A B))

include u in
theorem Primary.lattice_words :
    WordLimits R.fields (refinePeriod p) (refineCut c) (R.continued (R.lattice A B)) :=
  R.wordLimits (u.points R.M)

include u in
theorem Primary.lattice_iff [p.NeBot] [∀ d, (c d).NeBot]
    {x : Spatial} {q : Lists R.fields} {w : ℝ → W} {T : EnergyPair.Probes S}
    (v : represents R.fields q T) :
    FiniteTail R.fields (refinePeriod p) (refineCut c) (R.continued (R.lattice A B))
      R.roster x q w ↔ CommonEstimate R.fields x T w :=
  R.finite_iff (u.points R.M) v

#print axioms XuGap.SelectedSector.Primary.lattice
#print axioms XuGap.SelectedSector.Primary.lattice_lift
#print axioms XuGap.SelectedSector.Primary.lattice_words
#print axioms XuGap.SelectedSector.Primary.lattice_iff
end XuGap.SelectedSector
