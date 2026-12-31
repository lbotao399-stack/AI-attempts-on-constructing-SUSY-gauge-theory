import ChargeLimit.WardChain

/-! The current insertion tested with a differentiated ordered
probe is a value of the holomorphic disk integral. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}

def diskTerm (T : QuantumTheory) (l : Fin k → Paper.Field) (u : Input k) (j : Fin k)
    (μ : Fin 4) (m : ℕ) :=
  deform (T.continued l) (differentiated u j μ) (node m) u.radius

theorem term_holomorphic (W : IsWightman T) (l : Fin k → Paper.Field) (u : Input k)
    (j : Fin k) (μ : Fin 4) (m : ℕ) :
    DifferentiableOn ℂ (diskTerm T l u j μ m) disk :=
  deform_diff (W.analytic _) (differentiated u j μ).continuous
    (diff_compact u j μ) (node_pos m) (diff_box u j μ)

theorem sample_diff (T : QuantumTheory) (l : Fin k → Paper.Field)
    (u : Input k) (j : Fin k) (μ : Fin 4) (m n : ℕ) :
    T.schwinger l (diff (axis j μ) (u.probe m n)) =
      (factor l / u.phase * (jacAxis (u.slope m n) μ:ℂ)) * diskTerm T l u j μ m (node n) := by
  rw [QuantumTheory.schwinger,diskTerm,deform]
  conv_rhs => rw [substitute (node m) (u.slope_ne m n)]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [derivative_probe,sample_euclidean]
  change _ * factor l * T.continued l (euclidean y) =
    _ * (jac k (u.slope m n) • (differentiated u j μ (unmove (node m) (u.slope m n) y) *
      T.continued l (euclidean (move (node m) (u.slope m n)
        (unmove (node m) (u.slope m n) y)))))
  rw [move_unmove _ (u.slope_ne m n),real_smul]
  ring

end ChargeLimit.LatticeWard
