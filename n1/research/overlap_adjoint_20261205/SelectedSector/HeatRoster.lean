import SelectedSector.Bundle
import SelectedSector.LabelRead
import SelectedSector.OrderedWard

/-! Full Gram basis and its true word subsequence, including the
vacuum, with the original central probability. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

open NativeSchwartz
variable {H W L I J Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    [Encodable I] [Encodable J] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ}
variable {D : Heat F L I J} {X : ℕ → ActualGroundAtom F}

variable (R : Bundle D X C)

def Bundle.spectrum (l : Λ) : JointSpectrum (R.fiber l) := (R.draw l).1.spectrum

def Bundle.raw (l : Λ) : Raw (R.spectrum l) W L := (R.draw l).2.val

theorem Bundle.facts (l : Λ) :
    DrawFacts D R.A X (R.basis l) (R.draw l).1 (R.raw l) := (R.draw l).2.property

def Bundle.roster : Roster C R.spectrum (fun l => (R.raw l).fields) where
  b := D.vectors R.A X
  B := R.basis
  gram i j := by
    filter_upwards [R.same] with l hl
    rw [R.pair,Bundle.gram,hl]
    rfl
  fundamental := Eventually.of_forall R.dense
  vacuum := D.vacuum R.A X
  vacuum_read := Eventually.of_forall fun l => (R.facts l).vacuum

theorem Bundle.contains (w : List ℕ) : R.roster.contains (w.map X) :=
  ⟨wordIndex w,D.word R.A X w,Eventually.of_forall fun l => (R.facts l).words w⟩

variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J₀ : Current Q bar s}

def Bundle.tags (T : Tags F Q bar) (l : Λ) : Tags (R.raw l).fields Q bar :=
  (R.facts l).links.tags T

def Bundle.laws (N : Laws J₀ F) (l : Λ) (hd : Separated (R.raw l).fields) :
    Laws J₀ (R.raw l).fields := (R.facts l).links.laws N hd

variable [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [T2Space L] [SecondCountableTopology L]
theorem Heat.register (D : Heat F L I J) (C : Common S F Λ) (T : ActualOperators8Labels F)
    (r : ℕ → List (ActualGroundAtom F)) (x : ActualGroundAtom F) :
    ∃ X : ℕ → ActualGroundAtom F, ∃ R : Bundle D X C, ∀ i, R.roster.contains (r i) := by
  letI : Nonempty (ActualGroundAtom F) := ⟨x⟩
  obtain ⟨X,hX⟩ := alphabet r
  obtain ⟨R⟩ := D.bundle X C T
  refine ⟨X,R,fun i => ?_⟩
  obtain ⟨w,hw⟩ := hX i
  rw [← hw]
  exact R.contains w

#print axioms XuGap.SelectedSector.Bundle.spectrum
#print axioms XuGap.SelectedSector.Bundle.raw
#print axioms XuGap.SelectedSector.Bundle.facts
#print axioms XuGap.SelectedSector.Bundle.roster
#print axioms XuGap.SelectedSector.Bundle.contains
#print axioms XuGap.SelectedSector.Bundle.tags
#print axioms XuGap.SelectedSector.Bundle.laws
#print axioms XuGap.SelectedSector.Heat.register
end XuGap.SelectedSector
