import TargetCenteredSusceptibility.Reading

/-! The cofactor reading of the two bilinear rows, with no division by a small or vanishing determinant. -/

namespace TargetCenteredSusceptibility
open Paper Filter MeasureTheory Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
open DoubledMassNativeJets DoubledMassNativePhase DoubledMassNativeReparam
open DoubledMassTarget DoubledMassNativeIntegrability
noncomputable section
open TargetReconstruction
variable {N : ℕ+} {c : SU2 → ℝ}
variable {Z : Matrix Paper.Field Paper.Field ℂ}

def z (Z : Matrix Paper.Field Paper.Field ℂ) (u v : Bool) :=
  Z (.bilinear u) (.bilinear v)

def minor (Z : Matrix Paper.Field Paper.Field ℂ) :=
  z Z true true * z Z false false - z Z true false * z Z false true

def weight (Z : Matrix Paper.Field Paper.Field ℂ) (u : Bool) :=
  if u then z Z false false - z Z false true else z Z true true - z Z true false

theorem cofactor (Z : Matrix Paper.Field Paper.Field ℂ) (v : Bool) :
    ∑ u, weight Z u * Z (.bilinear u) (.bilinear v) = minor Z := by
  cases v <;> rw [Fintype.sum_bool] <;> simp [weight,minor,z] <;> ring

theorem undivided (N : ℕ+) (Z : Matrix Paper.Field Paper.Field ℂ) :
    ∑ u, weight Z u • column N Z u = minor Z • ∑ v, full N v := by
  simp_rw [column_eq,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,cofactor]

theorem weighted (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (h : Blocks Z) :
    (a:ℂ)^8 * minor Z ^ 2 * actualShiftSecond N β c =
      (1/8 : ℂ) * ∑ u, ∑ v, (weight Z u * weight Z v) * zeroMode N a β c Z u v := by
  have s : read N β c hc ((∑ u, weight Z u • column N Z u)^2) =
      minor Z ^ 2 * read N β c hc ((∑ v, full N v)^2) := by
    rw [undivided,pow_two,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,pow_two,pow_two]
    ring
  rw [second_read _ _ hc]
  calc
    _ = (1/8 : ℂ) * (a:ℂ)^8 * read N β c hc ((∑ u, weight Z u • column N Z u)^2) := by
      rw [s]
      ring
    _ = _ := by
      rw [pow_two]
      simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
        map_sum,map_smul,smul_eq_mul,reading _ _ _ hc h]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring

end
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.z
#print axioms TargetCenteredSusceptibility.minor
#print axioms TargetCenteredSusceptibility.weight
#print axioms TargetCenteredSusceptibility.cofactor
#print axioms TargetCenteredSusceptibility.undivided
#print axioms TargetCenteredSusceptibility.weighted
