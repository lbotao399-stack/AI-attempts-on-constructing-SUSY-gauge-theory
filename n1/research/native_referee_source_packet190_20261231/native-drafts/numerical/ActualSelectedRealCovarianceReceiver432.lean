import OriginalActualSelectedCovarianceDerived851
import ActualChronologicalSelectedWindowSupport432

/-! Original Components §2 fixed real Gaussian chart: covariance
y C/Reβ for Z, with Q=y^-1 C^-1 from the SAME selected native C.
Pay the actual factor ≤2, not an independent covariance. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open XuGap.ActualSelectedCovarianceDerived851
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

def actualComparisonCov (y βre : ℝ) (C : Matrix I I ℝ) : Matrix I I ℝ :=
  (y/βre) • C

theorem actualComparisonCov_inverse (y βre : ℝ) (Q C : Matrix I I ℝ)
    (hy:0<y)(hβ:0<βre)(hQC:(y • Q)*C=1):
    (βre • Q)*actualComparisonCov y βre C=1 :=by
  unfold actualComparisonCov
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [show βre*(y/βre)=y by field_simp]
  simpa [Matrix.smul_mul] using hQC

theorem actualComparisonCov_cap (y βre K : ℝ) (C : Matrix I I ℝ)
    (hy:0<y)(hβ:0<βre)(hyβ:y/2≤βre)(hK:0≤K)
    (hC:(K • (1:Matrix I I ℝ)-C).PosSemidef):
    ((2*K) • (1:Matrix I I ℝ)-actualComparisonCov y βre C).PosSemidef :=by
  have hratio:0≤y/βre:=div_nonneg hy.le hβ.le
  have hsmall:y/βre≤2:=(div_le_iff₀ hβ).mpr (by linarith)
  have hq:0≤(2-y/βre)*K:=mul_nonneg (sub_nonneg.mpr hsmall) hK
  have h1:=hC.smul hratio
  have h2:=Matrix.PosSemidef.one.smul (n:=I) hq
  have hr:=h1.add h2
  convert hr using 1
  unfold actualComparisonCov
  module

/-- The normalized complex selected density has a real comparison
law on the same I coordinates. These are the two exact covariance
hypotheses required by actualGeneratedFullSelectedIntegrated. -/
theorem actualComparisonCov_supply
    (y βre K:ℝ)(Q C:Matrix I I ℝ)(hy:0<y)(hβ:0<βre)(hyβ:y/2≤βre)
    (hK:0≤K)(hQC:(y • Q)*C=1)
    (hC:(K • (1:Matrix I I ℝ)-C).PosSemidef):
    let C0:=actualComparisonCov y βre C
    (βre • Q)*C0=1 ∧ ((2*K) • (1:Matrix I I ℝ)-C0).PosSemidef :=by
  exact ⟨actualComparisonCov_inverse y βre Q C hy hβ hQC,
    actualComparisonCov_cap y βre K C hy hβ hyβ hK hC⟩

#print axioms actualComparisonCov_inverse
#print axioms actualComparisonCov_cap
#print axioms actualComparisonCov_supply
end Step17Source.Occupied.Marked
