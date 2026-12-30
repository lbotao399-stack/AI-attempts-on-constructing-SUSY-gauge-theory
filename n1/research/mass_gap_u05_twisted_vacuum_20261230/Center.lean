import TwistedVacuum.Face
import LatticeDag.PeriodicAlgebra

/-! The two magnetic seam lifts anticommute. Their conjugations commute. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
variable {n : ℕ} [NeZero n]


def turn (μ : Fin 4) : MulAut SU2 := MulAut.conj (Magnetic.omega μ)

theorem central_sign {a b : SU2} (h : fundamental a = - fundamental b) :
    MulAut.conj a = MulAut.conj b := by
  ext1 x
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental _ = fundamental _
  simp [MulAut.conj_apply,fund_mul,fund_inv,h]

theorem square_sign (μ : Fin 4) : Magnetic.omega μ = 1 ∨
    fundamental (Magnetic.omega μ * Magnetic.omega μ) = -fundamental 1 := by
  fin_cases μ
  · right
    change colorBasis 0 * colorBasis 0 = -(1 : Mat2)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [colorBasis,Matrix.mul_apply,Fin.sum_univ_two]
  · right
    change colorBasis 1 * colorBasis 1 = -(1 : Mat2)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [colorBasis,Matrix.mul_apply,Fin.sum_univ_two]
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem turn_square (μ : Fin 4) : turn μ * turn μ = 1 := by
  unfold turn
  rcases square_sign μ with h|h
  · simp [h]
  · rw [← map_mul, central_sign h, map_one]

theorem turn_comm (μ ν : Fin 4) : turn μ * turn ν = turn ν * turn μ := by
  have h : turn 0 * turn 1 = turn 1 * turn 0 := by
    unfold turn
    rw [← map_mul,← map_mul]
    exact central_sign Magnetic.omega_flux
  have e₂ : turn 2 = 1 := map_one (MulAut.conj : SU2 →* MulAut SU2)
  have e₃ : turn 3 = 1 := map_one (MulAut.conj : SU2 →* MulAut SU2)
  have choices (t : Fin 4) : t = 0 ∨ t = 1 ∨ turn t = 1 := by
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by revert t; decide) with e|e|e|e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (e.symm ▸ e₂))
    · exact Or.inr (Or.inr (e.symm ▸ e₃))
  rcases choices μ with rfl|rfl|e <;> rcases choices ν with rfl|rfl|f <;>
    simp_all only [mul_one, one_mul, h]

theorem turn_twice (μ : Fin 4) (u : SU2) : turn μ (turn μ u) = u := by
  change (turn μ * turn μ) u = u
  rw [turn_square]
  rfl

theorem turn_face (μ : Fin 4) (β : ℝ) (u v : SU2) :
    face β (turn μ u) (turn μ v) = face β u v := by
  unfold turn
  rw [MulAut.conj_apply,MulAut.conj_apply,face_right,face_left]

#print axioms TwistedVacuum.turn
#print axioms TwistedVacuum.central_sign
#print axioms TwistedVacuum.square_sign
#print axioms TwistedVacuum.turn_square
#print axioms TwistedVacuum.turn_comm
#print axioms TwistedVacuum.turn_twice
#print axioms TwistedVacuum.turn_face

end TwistedVacuum
end
