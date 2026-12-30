import TwistedVacuum.PairProduct

/-! The test with no intervening propagation reads one factor of one plus mass per independent pair. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable [NormedAlgebra ℝ A] [CompleteSpace A]
variable {I : Type}
variable {ω : A →L[ℂ] ℂ} {u v : I → A}
variable [IsScalarTower ℝ ℂ A]

structure PairedState (ω : A →L[ℂ] ℂ) (u v : I → A) : Prop extends Oriented ω u v where
  normalized : ω 1 = 1
  left : ∀ i T, ω (v i * T) = 0
  right : ∀ i T, ω (T * u i) = 0

omit [CompleteSpace A] in
theorem PairedState.factor (h : PairedState ω u v) (i : I) (m : ℝ) (T M : A)
    (ht : Commute T (v i)) (hu : Commute (u i) M) (hv : Commute (v i) M) :
    ω (T * exponential (m • u i) * (exponential (v i) * M)) =
      (1 + (m : ℂ)) * ω (T * M) := by
  have hnil : (m • u i) * (m • u i) = 0 := by
    rw [smul_mul_assoc,mul_smul_comm,h.up]
    have h0 : m • (0 : A) = 0 := by rw [Algebra.smul_def,mul_zero]
    rw [h0,h0]
  have h₁ : ω (T * (v i * M)) = 0 := by
    rw [← mul_assoc,ht.eq,mul_assoc,h.left]
  have h₂ : ω (T * u i * M) = 0 := by
    rw [mul_assoc,hu.eq,← mul_assoc,h.right]
  have h₃ : ω (T * u i * (v i * M)) = ω (T * M) := by
    rw [mul_assoc T,← mul_assoc (u i),(hu.mul_left hv).eq,← mul_assoc,h.refill]
  rw [pair_nilpotent hnil,pair_nilpotent (h.down i)]
  simp only [mul_add,add_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc,
    map_add,ContinuousLinearMap.map_smul_of_tower,h₁,h₂,h₃,Complex.real_smul]
  ring

#print axioms TwistedVacuum.PairedState
#print axioms TwistedVacuum.PairedState.factor

end TwistedVacuum
end
