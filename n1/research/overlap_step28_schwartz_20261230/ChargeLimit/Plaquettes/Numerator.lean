import ChargeLimit.Plaquettes.Compare

/-! A common bound for every nonnegative continuous test whose one-link Haar integral is below a fixed cubic budget. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}
open Haar (Edge)
open Bulk (dir rank vertices pivots square changeAt hit miss pivot)
variable {e f : Edge (N*2)}
open Gibbs (kernel gaussian)
variable {w : SU2 → ℝ} {b : Bool}
variable {σ : Equiv.Perm (Fin 4)} {a : Paper.Lattice (N*2)}

lemma numerator_le (K : Force.Collar c) (hr : 0 < r) (hc : 1 ≤ C)
    (h : Gibbs.gaussian (β/2) ≤ C*r^3) (hn : ∀ g, 0 ≤ w g) (hi : (∫ g, w g ∂haar) ≤ A*r^3)
    (ha : 0 ≤ A) (N : ℕ+) :
    numerator K N β w * r^9 ≤
      Bulk.fieldFactor N β * (K.C^96 * (C+A)^48 * r^144)^count N := by
  have hp : 0 < C := zero_lt_one.trans_le hc
  have hh := add_le_add h hi
  rw [← add_mul] at hh
  have he := pow_le_pow_left₀ (add_nonneg (Gibbs.gaussian_pos _) (integral_nonneg hn)) hh
    (3*(vertices (N*2)).card)
  have ht := (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ r^9)).trans
    (Bulk.exponent (hc.trans (le_add_of_nonneg_right ha)) hr N)
  rw [numerator,mul_assoc,pre,Bulk.face_count,pow_mul,
    mul_assoc (K.C ^ _),mul_pow (K.C ^ _),← mul_assoc (Bulk.fieldFactor _ _)
      ((K.C^96)^count N) (((C+A)^48*r^144)^count N)]
  exact mul_le_mul_of_nonneg_left ht (by rw [← pow_mul,← Bulk.face_count]; exact (pre_pos K N β).le)

end ChargeLimit.Plaquettes
