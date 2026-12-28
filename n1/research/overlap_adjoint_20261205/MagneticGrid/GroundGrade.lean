import GroundGram

/-!
# Chirality of the actual trial subspaces on every grid
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental colorBasis)
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.MagneticSpin947 (Spin)
open scoped ComplexConjugate
open XuGap.MagneticMixedDerivatives947 (magneticC cov pD)
open XuGap.MagneticPhysicalSeam947 (phase)
open XuGap.MagneticNegativeFlux947 (negativeC negativePhase)

open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin)
open XuGap.MagneticSpin947 (gamma)
open XuGap.MagneticGroundCover947 XuGap.MagneticGroundNull947 XuGap.MagneticGroundFrameActual947
open XuGap.MagneticDiracAnticommutator947 (D)
open XuGap.MagneticNegativeFlux947 (negativeD)
open XuGap.NativeGridStep947 (nativeSample)
open XuGap.NativeGridCells947 (corner)
open XuGap.NativeGridChargedGram947
variable {n : ℕ}

def trialPlus (n : ℕ) : Submodule ℂ (Fields n) :=
  Submodule.span ℂ (Set.range fun i => sample n (preferred i))

def trialMinus (n : ℕ) : Submodule ℂ (Fields n) :=
  Submodule.span ℂ (Set.range fun i => sample n (oppositeColumn i))

theorem preferred_test (j : Preferred) : ContDiff ℝ 2 (preferred j) ∧
    periodicColor (preferred j) ∧ harmonic 0 (preferred j) := by
  rcases j with r|r|i
  · exact ⟨positive_smooth r,positive_period r,positive_null r⟩
  · exact ⟨negative_smooth r,negative_period r,negative_null r⟩
  · exact ⟨neutral_smooth _,neutral_period _,neutral_null _⟩

theorem opposite_test (j : Fin 2) : ContDiff ℝ 2 (oppositeColumn j) ∧
    periodicColor (oppositeColumn j) ∧ harmonic 0 (oppositeColumn j) :=
  ⟨neutral_smooth _,neutral_period _,neutral_null _⟩

theorem physical_color (a : Fin 3 → ℂ) (v : Spin) (j : Fin 3) (k : Fin 4) :
    tint a v j k = a j * toPhysical v k := rfl

theorem preferred_slots (i : Preferred) (x : Vec) (j : Fin 3) :
    preferred i x j 2 = 0 ∧ preferred i x j 3 = 0 := by
  rcases i with r|r|i
  · simp [preferred,positiveColumn,colored,physical_color,toPhysical,
      positiveGroundCover,spin0Embed]
  · simp [preferred,negativeColumn,colored,physical_color,toPhysical,
      negativeGroundCover,XuGap.MagneticSpin947.spinJ,positiveGroundCover,spin0Embed]
  · fin_cases i <;> simp [preferred,neutralColumn,colored,physical_color,toPhysical,
      unitSpin,startAxis]

theorem opposite_slots (i : Fin 2) (x : Vec) (j : Fin 3) :
    oppositeColumn i x j 0 = 0 ∧ oppositeColumn i x j 1 = 0 := by
  fin_cases i <;> simp [oppositeColumn,neutralColumn,colored,physical_color,toPhysical,
    unitSpin,otherAxis]

theorem trial_plus (n : ℕ) : trialPlus n ≤ physicalPlus n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [SetLike.mem_coe,physicalPlus_iff]
  intro x j
  have h := preferred_slots i (vertex x) j
  change ((n:ℝ)⁻¹^2 • preferred i (vertex x)) j 2 = 0 ∧
    ((n:ℝ)⁻¹^2 • preferred i (vertex x)) j 3 = 0
  simp [h.1,h.2]

theorem trial_minus (n : ℕ) : trialMinus n ≤ (physicalPlus n)ᗮ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply ((physicalPlus n).mem_orthogonal _).mpr
  intro u hu
  rw [physicalPlus_iff] at hu
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro x _
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro j _
  change ⟪u x j,((n:ℝ)⁻¹^2 • oppositeColumn i (vertex x)) j⟫_ℂ = 0
  have h := opposite_slots i (vertex x) j
  simp [PiLp.inner_apply,Fin.sum_univ_four,h.1,h.2,(hu x j).1,(hu x j).2]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.preferred_test
#print axioms XuGap.MagneticGrid.opposite_test
#print axioms XuGap.MagneticGrid.physical_color
#print axioms XuGap.MagneticGrid.preferred_slots
#print axioms XuGap.MagneticGrid.opposite_slots
#print axioms XuGap.MagneticGrid.trial_plus
#print axioms XuGap.MagneticGrid.trial_minus
