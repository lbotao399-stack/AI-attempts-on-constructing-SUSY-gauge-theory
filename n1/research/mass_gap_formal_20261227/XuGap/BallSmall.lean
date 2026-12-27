import XuGap.BallObservation

/-!
# Uniform small-region estimate for every even contraction, Xu D.2
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {V X : H →L[ℂ] H} {E r R : ℝ} {f : ContDiffBump (0:ℝ)}
    {M : StarSubalgebra ℂ (H →L[ℂ] H)}

/-- V is P_E in the original units. The same projection is the band
at Er in units with Hamiltonian rH and charges scaled by sqrt r. -/
def EvenLocalBand (R : ℝ) (f : ContDiffBump (0:ℝ)) (E r : ℝ)
    (V : H →L[ℂ] H) (Ω : H) (M : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∀ A ∈ M, IsSelfAdjoint A → ‖A‖ ≤ 1 → Nonempty (BallObservation R f (E*r) V Ω A)

theorem EvenLocalBand.estimate (a : EvenLocalBand R f E r V Ω M) (u : BallPartition)
    (hs : 4*1*f.rOut ≤ 1) (he : E*r ≤ 1) (h : X ∈ M) (hx : ‖X‖ ≤ 1) :
    ‖centeredRead V Ω X‖ ≤ (8*u.cost R f) * (E*r) := by
  obtain ⟨A,B,ha,hb,sa,sb,na,nb,eq⟩ := split_contraction M h hx
  obtain ⟨p⟩ := a A ha sa na
  obtain ⟨q⟩ := a B hb sb nb
  rw [eq,centeredRead_linear]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul Complex.I (centeredRead V Ω B),Complex.norm_I,one_mul]
  linarith [p.bound u hs he,q.bound u hs he]

theorem small_ball (R : ℝ) :
    ∃ (f : ContDiffBump (0:ℝ)) (C : ℝ), 4*1*f.rOut ≤ 1 ∧ 0 ≤ C ∧
    ∀ {E r : ℝ} {V : H →L[ℂ] H} {Ω : H} {M : StarSubalgebra ℂ (H →L[ℂ] H)},
      EvenLocalBand R f E r V Ω M → E*r ≤ 1 → ∀ X ∈ M, ‖X‖ ≤ 1 →
        ‖V * (X - ⟪Ω,X Ω⟫_ℂ • (1 : H →L[ℂ] H)) * V‖ ≤ C * E * r := by
  obtain ⟨u⟩ := ball_partition
  obtain ⟨g,hg⟩ := exists_short_time 1 zero_le_one
  refine ⟨g,8*u.cost R g,hg,mul_nonneg (by norm_num) (u.nonneg R g),?_⟩
  intro E r V Ω M a he X h hx
  rw [mul_assoc _ E r]
  exact a.estimate u hg he h hx

#print axioms XuGap.EvenLocalBand.estimate
#print axioms XuGap.small_ball

end XuGap
