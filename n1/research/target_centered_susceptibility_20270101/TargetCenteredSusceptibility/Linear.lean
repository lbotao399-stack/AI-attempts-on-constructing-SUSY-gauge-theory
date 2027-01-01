import TargetCenteredSusceptibility.Common

/-! The massless reading on the entire finite Grassmann algebra of constant insertions. -/

namespace TargetCenteredSusceptibility
open Paper Filter MeasureTheory Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
open DoubledMassNativeJets DoubledMassNativePhase DoubledMassNativeReparam
open DoubledMassTarget DoubledMassNativeIntegrability
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ}

def read (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (hc : IsCutoff c) : Grassmann N →ₗ[ℂ] ℂ where
  toFun O := (∫ U, nativeDensity β c O U ∂gaugeMeasure (N*2)) / vacuumZ N β c
  map_add' A B := by
    have e : nativeDensity β c (A+B) = nativeDensity β c A + nativeDensity β c B := by
      funext U
      simp only [nativeDensity,Pi.add_apply,mul_add,map_add]
    rw [e,Pi.add_def,integral_add (nativeDensity_integrable _ _ _ hc _)
      (nativeDensity_integrable _ _ _ hc _), add_div]
  map_smul' z A := by
    have e : nativeDensity β c (z • A) = fun U => z * nativeDensity β c A U := by
      funext U
      simp only [nativeDensity,mul_smul_comm,map_smul,smul_eq_mul]
      ring
    rw [e,integral_const_mul]
    simp [smul_eq_mul,mul_div_assoc]

theorem read_eq (β : ℝ) (hc : IsCutoff c) (A : Grassmann N) :
    read N β c hc A = expectation β c (fun _ => A) := rfl

def bilinear (x : Lattice N) (u : Bool) : Grassmann N :=
  latticeField x (trivialField (N*2)) (.bilinear u)

def full (N : ℕ+) (u : Bool) := ∑ x : Lattice N, bilinear x u

theorem shifted (U : GaugeField (N*2)) :
    shiftedMark U = (1/2 : ℂ) • ∑ u : Bool, full N u := by
  rw [Fintype.sum_bool]
  simp only [full,← Finset.sum_add_distrib,Finset.smul_sum]
  rfl

theorem second_read (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    actualShiftSecond N β c = (1/8 : ℂ) * read N β c hc ((∑ u : Bool, full N u)^2) := by
  have e (U : GaugeField (N*2)) :
      (1/2 : ℂ) • (shiftedMark U)^2 = (1/8 : ℂ) • ((∑ u : Bool, full N u)^2) := by
    rw [shifted,pow_two,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,pow_two]
    norm_num
  unfold actualShiftSecond
  simp_rw [e]
  change read N β c hc ((1/8 : ℂ) • _) = _
  rw [map_smul,smul_eq_mul]

end
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.read
#print axioms TargetCenteredSusceptibility.read_eq
#print axioms TargetCenteredSusceptibility.bilinear
#print axioms TargetCenteredSusceptibility.full
#print axioms TargetCenteredSusceptibility.shifted
#print axioms TargetCenteredSusceptibility.second_read
