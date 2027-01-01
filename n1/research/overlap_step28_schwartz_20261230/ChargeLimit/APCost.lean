import ChargeLimit.APPeriodic
import ChargeLimit.TreePlanes

/-! The lattice momentum and the sharp two-profile forward difference. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}

def latticeSq (t : ℝ) := (2 * Real.sin (t/2))^2

lemma root_sq (N : ℕ+) : Complex.normSq (rootOf N - 1) = latticeSq (mesh N) := by
  have he : Complex.normSq (rootOf N) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self,Complex.ofReal_one]
    exact root_unit N
  have ht := Real.cos_two_mul' (mesh N / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  rw [Complex.normSq_sub,he,Complex.normSq_one,map_one,mul_one,rootOf,phaseOf,
    Complex.exp_ofReal_mul_I_re,latticeSq]
  nlinarith [Real.sin_sq_add_cos_sq (mesh N/2)]

lemma lattice_pos (n : 1 < N.val) : 0 < latticeSq (mesh N) := by
  rw [← root_sq]
  exact Complex.normSq_pos.mpr (sub_ne_zero.mpr (root_ne n))

lemma diff_cost (cut x : Lattice N) (j : Fin 4) :
    Whitney.diff j (cosSite cut j) x ^ 2 + Whitney.diff j (sinSite cut j) x ^ 2 =
      latticeSq (mesh N) := by
  have ht : Complex.normSq (tone cut j x) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self,Complex.ofReal_one]
    exact tone_unit cut j x
  have he : tone cut j (x + unitStep j) - tone cut j x = (rootOf N - 1) * tone cut j x := by
    rw [tone_step,if_pos rfl,sub_mul,one_mul]
  have hh := congrArg Complex.normSq he
  rw [Complex.normSq_mul,ht,mul_one,root_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,← sq,← sq] at hh
  exact hh

end ChargeLimit.Screening
