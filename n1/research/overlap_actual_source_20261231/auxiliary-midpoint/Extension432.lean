import Intertwine432
import NativeFlow432

/-! Matching extends to ordinary exponentials, without a formal-power-series hypothesis. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {Q A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
variable {F : Fermions Q A} {G : Fermions Q B} {occ : Q → Bool}
variable {X X' : A} {Y Y' : B}
variable [NormedAlgebra ℝ A] [NormedAlgebra ℝ B]
variable [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ ℂ B]

theorem Implements.real (c : ℝ) (h : Implements F G X Y) :
    Implements F G (c • X) (c • Y) := by
  rw [← IsScalarTower.algebraMap_smul ℂ c X,← IsScalarTower.algebraMap_smul ℂ c Y]
  exact h.scale c

omit [NormedAlgebra ℝ A] [NormedAlgebra ℝ B] [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ ℂ B] in
theorem implements_limit {P : ℕ → A} {R : ℕ → B}
    (h : ∀ n, Implements F G (P n) (R n))
    (hx : Tendsto P atTop (𝓝 X)) (hy : Tendsto R atTop (𝓝 Y)) :
    Implements F G X Y := by
  intro U V e w
  have tx := ((F.vacuum.continuous.tendsto _).comp
    ((hx.mul_const U).const_mul (word F w)))
  have ty := ((G.vacuum.continuous.tendsto _).comp
    ((hy.mul_const V).const_mul (word G w)))
  exact tendsto_nhds_unique (tx.congr' (Eventually.of_forall (fun n => h n e w))) ty

theorem Implements.exp [NormOneClass A] [NormOneClass B] [CompleteSpace A] [CompleteSpace B]
    (h : Implements F G X Y) : Implements F G (exponential X) (exponential Y) := by
  refine implements_limit (fun n => ?_) (exponential_limit X 0) (exponential_limit Y 0)
  unfold corrected
  exact ((implements_one F G).add
    ((h.add ((implements_zero F G).real (n:ℝ)⁻¹)).real (n:ℝ)⁻¹)).pow n

#print axioms TwistedVacuum.Implements.real
#print axioms TwistedVacuum.implements_limit
#print axioms TwistedVacuum.Implements.exp

end TwistedVacuum
end
