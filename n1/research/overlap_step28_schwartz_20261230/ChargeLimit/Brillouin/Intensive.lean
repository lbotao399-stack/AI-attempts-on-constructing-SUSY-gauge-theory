import ChargeLimit.Brillouin.Gap

/-! The pressure difference per coarse site of the two original finite integrals. Its comparison target is now a single explicit integral. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brillouin

open Matrix
open Propagator (flat fourier eigen momentum)
open FlatDet (reference)
open Bulk (count)
variable {N : ℕ+} {cut : Paper.Lattice N} {k : Paper.Lattice N} {m r t x y : ℝ}
open FlatPressure (mesh root excess)
open FlatDet (tax)
open Minor (bosonic fermionic)
open MassBound (partition)
variable {β : ℝ} {c : SU2 → ℝ}

def intensive (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (m : ℝ) :=
  (Real.log (partition N β c m) - Real.log (bosonic N β c)) / count N

lemma identity (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (m : ℝ) :
    intensive N β c m - pressure m =
      excess N β c m + (finite (opposite N) m - pressure m) := by
  rw [intensive,excess,finite,sub_div]
  ring

lemma mesh_le (N : ℕ+) (hb : 0 < β) : (N.val:ℝ)⁻¹ ≤ mesh N β :=
  le_add_of_nonneg_right (inv_pos.mpr (Real.rpow_pos_of_pos hb _)).le

structure Comparison (c : SU2 → ℝ) where
  threshold : ℝ
  large : 1 ≤ threshold
  K : ℝ
  pos : 0 < K
  upper : ∀ {N : ℕ+} {β m : ℝ}, threshold ≤ β → m ∈ Icc (0:ℝ) 1 →
    intensive N β c m - pressure m ≤ K * mesh N β
  absolute : ∀ {N : ℕ+} {β m : ℝ}, threshold ≤ β → m ∈ Ioc (0:ℝ) 1 →
    |intensive N β c m - pressure m| ≤ tax m * (K * mesh N β)

end ChargeLimit.Brillouin
