import TargetLocalPairMass.Sites

/-! The exact total one-point contribution, with the first mass coefficient kept. -/

namespace TargetLocalPairMass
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
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
def marginal (β : ℝ) (hc : IsCutoff c) (x : Paper.Lattice N) : ℝ :=
  (read N β c hc (localRawMass x)).re

def joint (β : ℝ) (hc : IsCutoff c) (x y : Paper.Lattice N) : ℝ :=
  (read N β c hc (localRawMass x * localRawMass y)).re

theorem marginal_nonneg (β : ℝ) (hc : IsCutoff c) (x : Paper.Lattice N) :
    0 ≤ marginal β hc x := (Complex.nonneg_iff.mp (raw_single β hc x)).1

theorem joint_nonneg (β : ℝ) (hc : IsCutoff c) (x y : Paper.Lattice N) :
    0 ≤ joint β hc x y := (Complex.nonneg_iff.mp (raw_pair β hc x y)).1

theorem linear_sum (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    ∑ x : Paper.Lattice N, read N β c hc (localRawMass x) =
      12 * (Fintype.card (Paper.Lattice N) : ℂ) + 2 * oddMass N β c := by
  have s : ∑ u : Bool, full N u = ∑ x : Paper.Lattice N,
      (localRawMass x - (12 : ℂ) • (1 : Grassmann N)) := by
    rw [Fintype.sum_bool,full,full,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => literalBilinears x (trivialField (N*2))
  rw [centered_first N β hc,s, map_sum]
  simp only [map_sub,map_smul,smul_eq_mul,unit_read, mul_one,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem total_marginal (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    ∑ x : Paper.Lattice N, marginal β hc x =
      12 * (Fintype.card (Paper.Lattice N) : ℝ) + 2 * ‖oddMass N β c‖ := by
  have u := congrArg Complex.re (linear_sum N β hc)
  rw [norm_is_real (show 0 ≤ oddMass N β c from polynomial_nonneg N β hc 1)]
  have a : 12 * (Fintype.card (Paper.Lattice N) : ℂ) =
      ((12 * (Fintype.card (Paper.Lattice N) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [a,Complex.re_sum,Complex.add_re,Complex.ofReal_re,← Complex.ofReal_ofNat,
    Complex.re_ofReal_mul] at u
  exact u

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.marginal
#print axioms TargetLocalPairMass.joint
#print axioms TargetLocalPairMass.marginal_nonneg
#print axioms TargetLocalPairMass.joint_nonneg
#print axioms TargetLocalPairMass.linear_sum
#print axioms TargetLocalPairMass.total_marginal
