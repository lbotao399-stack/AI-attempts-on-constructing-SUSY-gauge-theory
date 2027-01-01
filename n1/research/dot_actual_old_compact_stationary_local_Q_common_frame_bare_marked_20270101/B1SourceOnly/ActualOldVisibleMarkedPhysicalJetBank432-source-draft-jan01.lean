import ActualOldVisibleBareExteriorTestCharge432
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Original Fields(3) mixed curvature and profile jet of the complete
actual marked coefficient bank, before the bare test contraction.
The germ is the same physical selected chart. Wrong grade vanishes
coefficientwise on that germ, hence every fixed derivative vanishes.
Do not differentiate a discontinuous branch-selection predicate;
actual same-germ grade and ContDiff are required. -/
noncomputable section
open Filter Topology
open scoped BigOperators
open ReadingFit
open WeightTurn OrderedIndex
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.ActualExteriorCoefficientRead851
namespace ActualOldVisiblePhysical432

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {E O : Type*} [Fintype E] [LinearOrder E] [Fintype O] [LinearOrder O]

def actualMarkedCoefficientJet432 (G : X → Finset E → CoeffExt (Out:=O))
    (m : ℕ) (x : X) (v : Fin m → X) (I : Finset E) : CoeffExt (Out:=O) :=
  ∑ o : Finset O,
    (iteratedFDeriv ℝ m (fun z => actualOutputCoefficient o (G z I)) x v) •
      actualOutputBasis o

theorem actualMarkedCoefficientJet_read432
    (G : X → Finset E → CoeffExt (Out:=O)) (m : ℕ) (x : X)
    (v : Fin m → X) (I : Finset E) (o : Finset O) :
    actualOutputCoefficient o (actualMarkedCoefficientJet432 G m x v I) =
      iteratedFDeriv ℝ m (fun z => actualOutputCoefficient o (G z I)) x v := by
  classical
  simp [actualMarkedCoefficientJet432,actualOutputCoefficient,map_sum,map_smul,
    Module.Basis.coord_apply]

theorem actualMarkedCoefficientJet_grade432
    (G : X → Finset E → CoeffExt (Out:=O)) (q : E → ZMod 4) (ch : O → ZMod 4)
    (m : ℕ) (x : X) (v : Fin m → X)
    (h : ∀ᶠ z in 𝓝 x, actualOldMarkedBankGrade432 q ch (G z)) :
    actualOldMarkedBankGrade432 q ch (actualMarkedCoefficientJet432 G m x v) := by
  intro I o hn
  by_contra hBad
  have he : (fun z => actualOutputCoefficient o (G z I)) =ᶠ[𝓝 x]
      (fun _ => (0:ℂ)) := by
    filter_upwards [h] with z hz
    by_contra hv
    exact hBad (hz I o hv)
  have hDeriv := (he.iteratedFDeriv ℝ m).self_of_nhds
  exact hn (by rw [actualMarkedCoefficientJet_read432,hDeriv]; simp)

/-- The genuine bare Fields(3) test is this fixed finite exterior
contraction after taking the actual mixed directional jet in
curvature and profile coordinates. If the original test has an
additional differentiated factor, that exact dependence must first
be included in G, not silently frozen here. -/
theorem actualBarePhysicalJetRead432
    (G : X → Finset E → CoeffExt (Out:=O)) (m : ℕ) (x : X)
    (v : Fin m → X) (I : Finset E)
    (l : ReadingFit.Word) (f : ReadingFit.Atom → O → ℂ)
    (hDiff : ∀ o : Finset O, ContDiffAt ℝ m
      (fun z => actualOutputCoefficient o (G z I)) x) :
    iteratedFDeriv ℝ m (fun z => actualBareTestRead432 l f (G z I)) x v =
      actualBareTestRead432 l f (actualMarkedCoefficientJet432 G m x v I) := by
  have he : (fun z => actualBareTestRead432 l f (G z I)) =
      fun z => ∑ o : Finset O, actualBareTestRead432 l f (actualOutputBasis o) *
        actualOutputCoefficient o (G z I) := by
    funext z
    exact actualBareTestRead_expansion432 l f (G z I)
  rw [he,iteratedFDeriv_fun_sum_apply]
  · rw [actualBareTestRead_expansion432]
    simp only [ContinuousMultilinearMap.sum_apply,actualMarkedCoefficientJet_read432]
    apply Finset.sum_congr rfl
    intro o _
    change iteratedFDeriv ℝ m
      (fun z => actualBareTestRead432 l f (actualOutputBasis o) •
        actualOutputCoefficient o (G z I)) x v = _
    rw [iteratedFDeriv_const_smul_apply' (hDiff o)]
    rfl
  · intro o _
    exact (hDiff o).const_smul _

end ActualOldVisiblePhysical432
