import Su2Iteration.Conditional

/-! Divergence tested against each exterior polynomial, as a finite sum of separately integrable components of the actual transported current. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra

variable (r : FixedRegulator) (j : ℕ) (V : r.gaugeConfig) (m : ℝ)
  (P : SourcePolynomial (refined r j))

def currentRow (u : Test r.slots) (p : Bra r.slots) : SourcePolynomial (refined r j) :=
  fun U => gen (u ᵥ* (dilation r j U * axialQ U)) * chain r j U p

def current (u : Test r.slots) (p : Bra r.slots) :=
  onFiber r j V (testDensity (refined r j) m (currentRow r j u p * P))

theorem regular_chain (p : Bra r.slots) :
    Regular (refined r j) (fun U => chain r j U p) :=
  regular_observable (chain_observable r j (.const p))

theorem regular_current (u : Test r.slots) (p : Bra r.slots) :
    Regular (refined r j) (currentRow r j u p) := by
  apply Regular.mul _ (regular_chain r j p)
  refine ⟨_,observable_gen (fun U => u ᵥ* (dilation r j U * extendedAxial U))
    (continuous_const.matrix_vecMul ((dilation_continuous r j).matrix_mul continuous_extendedAxial)),?_⟩
  intro U hu
  dsimp only
  rw [extendedAxial_eq _ _ (physical_admitted hu)]

theorem current_sum (h : Regular (refined r j) P) (p : Bra r.slots) :
    (∑ i, current r j V m P (Pi.single i 1) (contractLeft (coordinate i) p)) =
      onFiber r j V (testDensity (refined r j) m
        (fun U => variation (axialQ U) (chain r j U p) * P U)) := by
  let F := fun i : r.slots => testDensity (refined r j) m
    (currentRow r j (Pi.single i 1) (contractLeft (coordinate i) p) * P)
  have hf (i) : Bounded (period r j) (F i) := ((regular_current r j _ _).mul h).read m
  have hs : onFiber r j V (fun U => ∑ i, F i U) = ∑ i, onFiber r j V (F i) :=
    integral_finset_sum _ fun i _ => fiber_exists r j V (hf i)
  change (∑ i, onFiber r j V (F i)) = _
  rw [← hs]
  apply congrArg (onFiber r j V)
  funext U
  simp only [F,testDensity,chain_variation,Finset.sum_mul,map_sum,Finset.mul_sum,Pi.mul_apply,
    currentRow,Matrix.single_vecMul,one_smul]

theorem divergence {μ : ℝ} (h : finiteTest (refined r j) μ P) (p : Bra r.slots) :
    (∑ i, current r j V m P (Pi.single i 1) (contractLeft (coordinate i) p)) +
    onFiber r j V (testDensity (refined r j) m
      (fun U => chain r j U p * variation (axialQ U) (P U))) +
    onFiber r j V (massReading (refined r j) m (fun U => chain r j U p * P U)) =
    onFiber r j V (indexReading (refined r j) m (fun U => chain r j U p * P U)) := by
  have g : Regular (refined r j) P := representative h
  rw [current_sum r j V m P g p]
  exact conditional_ward r j V m _ _ (regular_chain r j p) g

end XuGap.Su2Construction.Block
end
