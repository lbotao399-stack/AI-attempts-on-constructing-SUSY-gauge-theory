import ChargeLimit.Periodic.Price

/-! Combine the pointwise bound with a unitary shift. No summation loss over the volume. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FiniteDet (momentum slot)
open Screening (mesh mesh_pos)
open Infrared (z)
variable {N : ℕ+} {h m n K : ℝ} {u v w : Space} {x y : Lattice N}
  {i j a b : Fin 4} {c : Root} {s : Bool} {t : ℂ}
open RealWave (Pair)
open FiniteDet (flat move translate)
open scoped ComplexConjugate

lemma hop_entry (h : ℝ) (he : z 1 v = z 1 (u+w)) (hw : ∀ k, |w k| ≤ mesh N)
    (c : Root) (i a b : Fin 4) :
    ‖(wilson (charge c) i).hop 1 h u w a b‖ ≤
      8 * (64 * weight h v + 64 * weight h u + 32 * mesh N) := by
  have hv := Probe.four fun d => Probe.four (vertex_le h he hw c i a b d)
  simp only [wilson,of_apply,faces,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  exact (div_le_div_of_nonneg_right hv (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

lemma priced_entry (hm : 0 < m) (he : z 1 v = z 1 (u+w)) (hw : ∀ k, |w k| ≤ mesh N)
    (c : Root) (i a b : Fin 4) :
    ‖((weight (mesh N*m) u:ℂ)⁻¹ • ((weight (mesh N*m) v:ℂ)⁻¹ •
      (wilson (charge c) i).hop 1 (mesh N*m) u w)) a b‖ ≤ pointCap m * N.val := by
  have hh := physical_pos N hm
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,norm_mul,norm_mul,
    norm_weight hh,norm_weight hh]
  refine le_trans ?_ (first_price _ _ hm (mass_le _ u) (mass_le _ v))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hop_entry _ he hw c i a b)
    (inv_nonneg.mpr (weight_pos hh v).le)) (inv_nonneg.mpr (weight_pos hh u).le)

lemma shift_bound (hm : 0 < m) {σ : Equiv.Perm (Lattice N)}
    (he : FiniteDet.Routes momentum σ w) (hw : ∀ k, |w k| ≤ mesh N)
    (c : Root) (i : Fin 4) :
    ‖A N Pol (mesh N*m) * move (wilson (charge c) i) momentum σ (mesh N*m) w *
      A N Pol (mesh N*m)‖ ≤ 16 * pointCap m * N.val := by
  rw [FiniteDet.move,left,right]
  have hp := point_pos hm
  refine (slot_bound σ (K:=pointCap m * N.val) (by positivity)
    (fun x a b => priced_entry hm (he x) hw c i a b)).trans_eq ?_
  norm_num [Pol]
  ring

end ChargeLimit.VectorLoop.WindowBound
