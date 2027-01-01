import TargetForceContacts.Separated

/-! The finite Wilson polynomial is self-adjoint on every real turn, even where a series argument would not apply. -/

namespace TargetWardResponse
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open TargetOverlapRow
open TargetForceContacts

theorem polynomial_star {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Op ι)
    (s : IsSelfAdjoint H) (m : ℕ) : IsSelfAdjoint (approxP H m) := by
  have g : Commute H (slack H) :=
    (Commute.one_right H).sub_right (((Commute.refl H).pow_right 2).smul_right _)
  have e : Commute H (rsApprox H m) := Commute.sum_right _ _ _ fun k _ =>
    (g.pow_right k).smul_right _
  have p : star (rsApprox H m) = rsApprox H m := by
    simp only [rsApprox, star_sum, rsTerm, star_smul, star_trivial, star_pow, slack,
      star_sub, star_one, s.star_eq]
  rw [isSelfAdjoint_iff, approxP, star_smul, star_trivial, star_add, star_one,
    star_mul, p, star_smul, star_trivial, s.star_eq, (e.smul_left (1/16:ℝ)).eq]

theorem poly_real (cut : Paper.Lattice N) (V : GaugeField N) (m : ℕ) (x y : Component N) :
    approxP (hermitianWilson cut V) m x y =
      star (approxP (hermitianWilson cut V) m y x) := by
  rw [← hermitian_is]
  exact congrFun (congrFun
    (polynomial_star _ (frame adjointHom V cut).selfadjoint m).star_eq.symm x) y

end
end TargetWardResponse

#print axioms TargetWardResponse.polynomial_star
#print axioms TargetWardResponse.poly_real
