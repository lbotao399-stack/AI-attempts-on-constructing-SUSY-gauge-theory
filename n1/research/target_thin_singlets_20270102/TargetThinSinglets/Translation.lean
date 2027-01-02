import TargetThinSinglets.Marks

/-! Scalar shifts of the mark inside the same integral. Only powers of a single element are used in the exterior algebra. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
theorem translate (A : Grassmann N) (d : ℂ) (j : ℕ) :
    (A + d • (1 : Grassmann N))^j =
      ∑ i ∈ range (j+1), ((j.choose i : ℂ) * d^(j-i)) • A^i := by
  rw [((Commute.one_right A).smul_right d).add_pow]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_pow,one_pow,mul_smul_comm,mul_one,mul_smul, Nat.cast_smul_eq_nsmul,
    nsmul_eq_mul']

theorem translate_read (hc : IsCutoff c) (β : ℝ) (A : Grassmann N) (d : ℂ) (j : ℕ) :
    TargetCenteredSusceptibility.read N β c hc ((A + d • (1 : Grassmann N))^j) =
      ∑ i ∈ range (j+1), ((j.choose i : ℂ) * d^(j-i)) *
        TargetCenteredSusceptibility.read N β c hc (A^i) := by
  simp only [translate,map_sum,map_smul,smul_eq_mul]

end
end TargetThinSinglets

#print axioms TargetThinSinglets.translate
#print axioms TargetThinSinglets.translate_read
