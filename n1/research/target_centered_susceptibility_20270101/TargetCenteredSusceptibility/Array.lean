import TargetCenteredSusceptibility.Unmixed

/-! Both insertions on the same lattice, at the spacing, bare coupling and mixing matrix of one actual array. -/

namespace TargetCenteredSusceptibility
open Paper Filter MeasureTheory Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
open DoubledMassNativeJets DoubledMassNativePhase DoubledMassNativeReparam
open DoubledMassTarget DoubledMassNativeIntegrability
noncomputable section
open TargetReconstruction
variable {N : ℕ+} {c : SU2 → ℝ}
variable {Z : Matrix Paper.Field Paper.Field ℂ}

variable {p : ℕ → ℝ} {n : ℕ → ℕ → ℕ+} {b : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    (A : OneArray c p n b e)

def fitted (i j : ℕ) (u v : Bool) : ℂ :=
  zeroMode (n i j) (p i / n i j) (b i j) c (A.Z i j) u v

theorem cofactor_value (hc : IsCutoff c) (i j : ℕ) (s : OnSupport (n i j) c) :
    ((p i / n i j : ℝ) : ℂ)^8 * minor (A.Z i j)^2 *
      (arrayCenterSecond A i j - 3 * (Fintype.card (Lattice (n i j)) : ℂ)) =
    (1/8 : ℂ) * ∑ u, ∑ v, weight (A.Z i j) u * weight (A.Z i j) v * fitted A i j u v := by
  rw [arrayCenterSecond,← center_second_coeff,contact hc s,add_sub_cancel_right]
  exact weighted _ _ _ hc (A.blocks i j)

theorem array_bound (hc : IsCutoff c) (i j : ℕ) (s : OnSupport (n i j) c)
    (hp : 0 < p i) (r : Bool → ℂ)
    (hr : ∀ v, ∑ u, r u * A.Z i j (.bilinear u) (.bilinear v) = 1)
    {T : ℝ} (hT : ∀ u v, ‖fitted A i j u v‖ ≤ T) :
    ‖arrayCenterSecond A i j‖ ≤ 3 * (Fintype.card (Lattice (n i j)) : ℝ) +
      ((∑ u, ‖r u‖)^2 * T) / (8*(p i / n i j : ℝ)^8) := by
  rw [arrayCenterSecond,← center_second_coeff]
  exact restore _ _ _ hc (by positivity) (A.blocks i j) s r hr hT

end
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.fitted
#print axioms TargetCenteredSusceptibility.cofactor_value
#print axioms TargetCenteredSusceptibility.array_bound
