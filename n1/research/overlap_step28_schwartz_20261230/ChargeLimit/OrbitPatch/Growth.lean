import ChargeLimit.OrbitPatch.Feasible

/-! Explicit scale for all error terms. The extra one accounts for rounding the interpolation degree. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.OrbitPatch

open Haar (Links law Edge)
open Force (chord)
open Bulk (count rotations bump)
variable {N : ℕ+} {r s t β δ R L : ℝ} {g h : Links (Lattice N)}
  {V W : GaugeField N} {a b u v : SU2} {f k : GaugeField N → ℝ}
open Force (loop tr energy faces)
open TreeHaar (fill Free)
variable {c : SU2 → ℝ} {U Y : GaugeField (N*2)} {p : Force.Face N} {F : Links (Free N)}
open Minor (fermionic bosonic)
open LocalHaar (Space put get)
open Fluctuation (pf)
variable {A : Room c} {D : ℕ} {X : Space (Edge N)} {H : NearRay.Disk}
  {B : LocalHaar.Window}
open FlatDet (reference)
open NearRay (toll)
variable {M : Window}
variable {x y z : ℝ}

def size (N : ℕ+) (x : ℝ) := x⁻¹^2 * count N + 1
def growth (N : ℕ+) (x β : ℝ) := size N x * (1+Real.log β)

lemma size_ge (N : ℕ+) (x : ℝ) : 1 ≤ size N x :=
  le_add_of_nonneg_left (by positivity)

lemma growth_ge (N : ℕ+) (x : ℝ) (hb : 1 ≤ β) : size N x ≤ growth N x β :=
  le_mul_of_one_le_right (zero_lt_one.trans_le (size_ge ..)).le
    (le_add_of_nonneg_right (Real.log_nonneg hb))

lemma slope (N : ℕ+) (hx : 1 ≤ x) (hb : x^2 ≤ β) :
    (count N:ℝ) / grid β ≤ β * count N / grid β ∧
      β * count N / grid β ≤ growth N x β := by
  have hs := beta_one hx hb
  have hp := grid_pos (zero_lt_one.trans_le hs)
  refine ⟨div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hs) (by positivity),?_⟩
  refine le_trans ?_ (growth_ge N x hs)
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  have hh : β / grid β ≤ x⁻¹^2 := by
    rw [inv_pow,div_le_iff₀ (by positivity),← div_eq_inv_mul,
      le_div_iff₀' (sq_pos_of_pos (zero_lt_one.trans_le hx))]
    exact (mul_le_mul_of_nonneg_right hb (zero_lt_one.trans_le hs).le).trans
      ((sq β).ge.trans (grid_ge β))
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

end ChargeLimit.OrbitPatch
