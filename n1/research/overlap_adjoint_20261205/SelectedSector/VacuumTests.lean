import SelectedSector.Folded
import SelectedSector.LocalVacuum
import SelectedSector.Roster

/-! A countable family of vacuum norm probes gives the exact mixed
Radon-Nikodym Gram matrix of every registered word pair. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]
variable {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)]
    {T : ∀ l, JointSpectrum (K l)}
    {G : ∀ l, ContinuumFields (T l).resolution ι} {C : Common S F Λ}

def VacuumTests (C : Common S F Λ) (G : ∀ l, ContinuumFields (T l).resolution ι)
    (A : Cells Λ) (p q : List (ActualGroundAtom F)) : Prop :=
  ∀ i, TwoAxes C.ν (C.p (A.sets i) F.vacuum) (localVacuum G (A.sets i))
    (value F (folded p q)) (fun l => value (G l) (folded p q))

theorem VacuumTests.gram {A : Cells Λ} {p q : List (ActualGroundAtom F)}
    (h : VacuumTests C G A p q) (hd : ∀ᵐ l ∂C.ν, (G l).conjugate = F.conjugate) :
    actualCommonCentralRNGram C.p C.P (value F p) (value F q) =ᵐ[C.ν]
      (fun l => ⟪value (G l) p,value (G l) q⟫_ℂ) := by
  have hi := (localVacuum_read _ (A.measurable 0) (h 0)).1
  simp only [A.full,indicator_univ] at hi
  refine EventuallyEq.trans (A.unique (actualCommonCentralRNGram_integrable C.p C.P _ _) hi ?_) ?_
  · intro i
    rw [C.pair _ _ _ (A.measurable i),
      (localVacuum_read _ (A.measurable i) (h i)).2,
      folded_graph _ _ _ (C.P.graph _ (A.measurable i))]
  · filter_upwards [hd] with l hl
    exact folded_inner (G l) hl p q

/-- The extra register contains only actual ordered compact words.
The empty word is reserved for the original vacuum. -/
def testedRoster (C : Common S F Λ) (G : ∀ l, ContinuumFields (T l).resolution ι)
    (A : Cells Λ) (p : ℕ → List (ActualGroundAtom F))
    (h0 : p 0 = []) (hd : ∀ᵐ l ∂C.ν, (G l).conjugate = F.conjugate)
    (h : ∀ i j, VacuumTests C G A (p i) (p j))
    (hf : ∀ᵐ l ∂C.ν, Dense (↑(Submodule.span ℂ
      (range (fun i => value (G l) (p i)))) : Set (K l))) : Roster C T G where
  b i := value F (p i)
  B l i := value (G l) (p i)
  gram i j := (h i j).gram hd
  fundamental := hf
  vacuum := by rw [h0]; rfl
  vacuum_read := by rw [h0]; exact Eventually.of_forall fun _ => rfl

#print axioms XuGap.SelectedSector.VacuumTests
#print axioms XuGap.SelectedSector.VacuumTests.gram
#print axioms XuGap.SelectedSector.testedRoster
end XuGap.SelectedSector
