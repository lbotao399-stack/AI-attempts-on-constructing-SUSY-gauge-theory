import ChargeLimit.Plaquettes.Pack

/-! Vacuum estimates at any single fine or coarse square, with constants uniform in the base point and the seam. -/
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

lemma reverse (V : GaugeField N) (x : Paper.Lattice N) (i j : Fin 4) :
    chord (plaquette V x i j) = chord (plaquette V x j i) := by
  change chord (Forest.loop V x i j) = _
  rw [Forest.loop_swap,Forest.su.inv]
  rfl

lemma small_cont (y : Paper.Lattice (N*2)) (i j : Fin 4) : Continuous (small y i j) :=
  (Gibbs.continuous_chord.comp (turn_cont y i j)).pow 2

lemma large_cont (x : Paper.Lattice N) (i j : Fin 4) : Continuous (large x i j) :=
  (Gibbs.continuous_chord.comp ((turn_cont x i j).comp links_continuous)).pow 2

theorem upper (H : Estimates c) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β)
    (x : Paper.Lattice N) (y : Paper.Lattice (N*2)) (h : i ≠ j) :
    mean β c (small y i j) ≤ 2 * scale H N β ∧
    mean β c (large x i j) ≤ 8 * scale H N β := by
  have he := (Bulk.action_bound H N hc hb).2
  have hs : ∀ i j : Fin 4, i < j →
      mean β c (small y i j) ≤ 2 * scale H N β ∧
      mean β c (large x i j) ≤ 8 * scale H N β := by
    intro i j hij
    exact ⟨(pack β hc (small_cont y i j) (pack_small hij y)).trans
      (mul_le_mul_of_nonneg_left he (by norm_num)),
      (pack β hc (large_cont x i j) (pack_large hij x)).trans
        (mul_le_mul_of_nonneg_left he (by norm_num))⟩
  rcases lt_or_gt_of_ne h with hh|hh
  · exact hs _ _ hh
  rw [show small y i j = small y j i from funext fun U => congrArg (· ^ 2) (reverse U y i j),
    show large x i j = large x j i from funext fun U => congrArg (· ^ 2)
      (reverse (fermionLinks U) x i j)]
  exact hs _ _ hh

end ChargeLimit.Plaquettes
