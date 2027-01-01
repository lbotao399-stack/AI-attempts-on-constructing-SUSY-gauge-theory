import ChargeLimit.FlatGauge.Choice

/-! A four-dimensional periodic gauge with a dimension-independent transport estimate on each line. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatGauge

open Force (chord action)
open Bulk (count)
variable {N : ℕ+} {V : GaugeField N} {U : GaugeField (N*2)}
  {x : Paper.Lattice N} {i j : Fin 4} {L : ℕ+} {r : ℕ} {a b d δ ε : ℝ}

theorem partial_control (U : GaugeField (N*2)) (h : L.val ≤ N.val) (s : Finset (Fin 4)) :
    ∃ g : Paper.Lattice N → SU2, amount (gaugeTransform g (fermionLinks U)) s ≤
      ((2:ℝ)^s.card-1) * error N L (action U) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp [amount]⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg⟩ := ih
    have he (j : Fin 4) : plane (gaugeTransform g (fermionLinks U)) i j ≤ 8 * action U := by
      rw [invariant]
      exact curvature _ i j
    obtain ⟨t,ht⟩ := choose h hi he (Bulk.action_nn _)
    have hu : gaugeTransform t (gaugeTransform g (fermionLinks U)) =
        gaugeTransform (t*g) (fermionLinks U) := Forest.gauge_mul _ _ _
    rw [hu] at ht
    refine ⟨t*g, ht.trans ?_⟩
    rw [Finset.card_insert_of_notMem hi,pow_succ]
    linarith only [hg]

def distance (V : GaugeField N) := amount V Finset.univ

theorem control (U : GaugeField (N*2)) (h : L.val ≤ N.val) :
    ∃ g : Paper.Lattice N → SU2, distance (gaugeTransform g (fermionLinks U)) ≤
      120 * (count N:ℝ) / L.val + 960 * (L.val:ℝ)^2 * action U := by
  obtain ⟨g,hg⟩ := partial_control U h Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hg
  refine ⟨g,hg.trans_eq ?_⟩
  unfold error
  ring

lemma sum_distance (V : GaugeField N) :
    ∑ e : Haar.Edge N, chord (V e)^2 = distance V := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  rfl

end ChargeLimit.FlatGauge
