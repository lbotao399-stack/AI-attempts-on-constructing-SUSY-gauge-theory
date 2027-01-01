import ChargeLimit.Periodic.Quotient

/-! Normalized finite response with separate errors for the numerator and the physical Wilson action. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open Screening (mesh mesh_pos)
open RealWave (energy waves)
open Probe (faceCap)
variable {N : ℕ+} {h m n K L r t : ℝ} {i j : Fin 4} {c : Root} {s : Bool}
open HardStep (mode)
open Screening (circulation probe planes Plaq latticeSq)
variable {p : Plaq N} {x : Lattice N}
open BoxLaw (matterRatio)
open Thermal.Vacuum (curvature secant)
variable {T : Massless.Chart}

def loss (N : ℕ+) (t K L : ℝ) :=
  2*(K*(|t| * (N.val:ℝ)^3)^2 + fraction N t * |L|)

lemma loss_bound {a A : ℝ} (hn : 4 ≤ N.val) (e : i ≠ j) (hz : t ≠ 0) (ht : |t| ≤ 1)
    (hk : 0 < K) (ha : |a - t^2 * A| ≤ K * N.val^8 * t^4) :
    |a / Secant.cost N i j t - A / Screening.wilsonCost N| ≤
      loss N t K (A / Screening.wilsonCost N) := by
  have hc := Screening.cost_pos (N:=N) (by omega)
  refine divide (mul_pos (sq_pos_of_ne_zero hz) hc)
    (wilson_cost N e ht) (fraction_small N ht) ?_
  rw [mul_assoc (t^2),mul_div_cancel₀ _ hc.ne']
  refine ha.trans ?_
  calc
    _ = K*(|t| * (N.val:ℝ)^3)^2 * (t^2*(N.val:ℝ)^2) := by rw [mul_pow (|t|),sq_abs]; ring
    _ ≤ _ := by gcongr; exact HardStep.cost_lower hn

def margin (m : ℝ) (T : Massless.Chart) :=
  min 1 (min T.radius ((unitPrice m)⁻¹ / 2))

lemma margin_pos (m : ℝ) (T : Massless.Chart) : 0 < margin m T :=
  lt_min zero_lt_one (lt_min T.pos (half_pos (inv_pos.mpr (unitPrice_pos m))))

lemma inside (ht : |t| * (N.val:ℝ)^2 < margin m T) :
    |t| ≤ 1 ∧ |t| * (N.val:ℝ)^2 < T.radius ∧ |t| < disk N m / 2 := by
  have hn := period_ge N
  have h := le_mul_of_one_le_right (abs_nonneg t) hn
  have h' : |t| * (N.val:ℝ) ≤ |t| * (N.val:ℝ)^2 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hn (by decide)) (abs_nonneg _)
  obtain ⟨ha,hb⟩ := lt_min_iff.mp ht
  obtain ⟨hc,hd⟩ := lt_min_iff.mp hb
  refine ⟨(h.trans h').trans ha.le,hc,?_⟩
  have he := (lt_div_iff₀ (by positivity : 0 < (N.val:ℝ))).mpr (h'.trans_lt hd)
  exact he.trans_eq (by simp only [disk,div_eq_mul_inv,_root_.mul_inv_rev]; ring)

end ChargeLimit.VectorLoop.WindowBound
