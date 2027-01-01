import ChargeLimit.Bulk.Discard

/-! One exact Gaussian power controls the whole pure Wilson integral, with the stated normalization on every fine face. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open Force (chord faces)
variable {N : ℕ+} {x y : Lattice N} {i j k : Fin 4} {β r s : ℝ} {c : SU2 → ℝ}

lemma pure_upper (N : ℕ+) (K : Force.Collar c) (hb : 0 < β) :
    Minor.bosonic N β c ≤ (fieldFactor N β * K.C^(96*count N)) *
      Gibbs.gaussian (β/2)^(3 * (vertices (N*2)).card) := by
  have ht := continuous_finsetProd (pivots (N*2))
    (fun e _ => (kernel_cont (β/2)).comp (square_cont e))
  rw [← face_count,← square_law,← integral_const_mul]
  exact integral_mono (Minor.pure_integrable N β K.valid)
    ((continuous_const.mul ht).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (weight_upper K hb)

lemma fine_number (N : ℕ+) : 3 * (vertices (N*2)).card + 3 = 48 * count N := by
  rw [← mul_add_one,vertex_count,count,count,PNat.mul_coe]
  norm_num
  ring

lemma exponent {C : ℝ} (hc : 1 ≤ C) (hr : 0 < r) (N : ℕ+) :
    (C*r^3)^(3 * (vertices (N*2)).card) * r^9 ≤ (C^48*r^144)^count N := by
  have he := fine_number N
  rw [mul_pow,mul_assoc,← pow_mul,← pow_add,mul_pow,← pow_mul,← pow_mul]
  rw [show 3*(3*(vertices (N*2)).card)+9 = 144*count N by omega]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by omega)) (by positivity)

end ChargeLimit.Bulk
