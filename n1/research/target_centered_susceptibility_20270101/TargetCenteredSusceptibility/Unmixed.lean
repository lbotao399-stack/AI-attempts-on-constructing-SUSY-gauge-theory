import TargetCenteredSusceptibility.Price

/-! The four unsmeared bilinear correlations with unit mixing. The pair of sites is ordered and can coincide. -/

namespace TargetCenteredSusceptibility
open Paper Filter MeasureTheory Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
open DoubledMassNativeJets DoubledMassNativePhase DoubledMassNativeReparam
open DoubledMassTarget DoubledMassNativeIntegrability
noncomputable section
open TargetReconstruction
variable {N : ℕ+} {c : SU2 → ℝ}
variable {Z : Matrix Paper.Field Paper.Field ℂ}

theorem unit_blocks : Blocks 1 := by
  intro i j h
  have a : i ≠ j := by
    rintro rfl
    exact h Iff.rfl
  simp [a]

theorem unit_row (v : Bool) :
    ∑ u : Bool, (1 : ℂ) * (1 : Matrix Paper.Field Paper.Field ℂ)
      (.bilinear u) (.bilinear v) = 1 := by
  cases v <;> simp [Matrix.one_apply]

theorem original_pair (hc : IsCutoff c) (s : OnSupport N c) (β : ℝ) :
    (nativePoly N β c true).coeff 2 = 3 * (Fintype.card (Lattice N) : ℂ) +
      (1/8 : ℂ) * ∑ u, ∑ v, zeroMode N 1 β c 1 u v := by
  have t := matching N 1 β hc unit_blocks (fun _ => 1) unit_row
  rw [contact hc s,add_comm]
  exact congrArg (3 * (Fintype.card (Lattice N) : ℂ) + ·)
    (by simpa only [Complex.ofReal_one,one_pow,one_mul] using t)

theorem raw_price (hc : IsCutoff c) (s : OnSupport N c) (β : ℝ)
    {T : ℝ} (h : ∀ u v, ‖zeroMode N 1 β c 1 u v‖ ≤ T) :
    ‖(nativePoly N β c true).coeff 2‖ ≤
      3 * (Fintype.card (Lattice N) : ℝ) + T/2 := by
  refine (restore N 1 β hc zero_lt_one unit_blocks s (fun _ => 1) unit_row h).trans ?_
  norm_num
  linarith

end
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.unit_blocks
#print axioms TargetCenteredSusceptibility.unit_row
#print axioms TargetCenteredSusceptibility.original_pair
#print axioms TargetCenteredSusceptibility.raw_price
