import TargetStressTransfer.Edges

/-! A norm estimate for a map from the low band to its separated upper complement. No kernel expansion or finite-rank hypothesis is used. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
def changeBy (A X : Op) : Op := A * X - X * A

theorem outside (E : ℝ) : ‖1 - band U E‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa using closest U E v 0 ((U.low E).zero_mem)

theorem across (sp : U.SpectrumIn forwardCone)
    {u v F : ℝ} (p : 0 < u) (q : u < v) (r : v ≤ F)
    {X : Op} (low : X * band U u = X) (high : band U v * X = 0)
    (fin : band U F * X = X) :
    (v-u) * ‖X‖ ≤ ‖changeBy (momentum U F 0) X‖ := by
  let A := momentum U F 0
  have a := p.trans q
  suffices b : ‖X‖ ≤ (‖changeBy A X‖ + u*‖X‖)/v by
    change (v-u)*‖X‖ ≤ ‖changeBy A X‖
    linarith [(le_div_iff₀ a).mp b]
  apply X.opNorm_le_bound (by positivity)
  intro w
  have l : band U F (X w) = X w := DFunLike.congr_fun fin w
  have h : band U v (X w) = 0 := DFunLike.congr_fun high w
  have m := mem U F (X w)
  rw [l] at m
  have left : v * ‖X w‖ ≤ ‖A (X w)‖ := momentum_ge U sp (p.trans q) m h
  have t : ‖band U u w‖ ≤ ‖w‖ := ((band U u).le_opNorm w).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((windows U).bound _ p))
  have right : ‖X (A w)‖ ≤ ‖X‖ * (u * ‖w‖) := by
    have eq : X (A w) = X (A (band U u w)) := by
      have z : X * A = X * (A * band U u) := by
        rw [← show band U u * A = A * band U u from band_momentum U _ _ _,← mul_assoc,low]
      exact DFunLike.congr_fun z w
    rw [eq]
    exact (X.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((momentum_le U sp 0 p (q.le.trans r) (mem U u w)).trans
       (mul_le_mul_of_nonneg_left t p.le)) (norm_nonneg _))
  have sum := (norm_sub_norm_le (A (X w)) (X (A w))).trans ((changeBy A X).le_opNorm w)
  rw [div_mul_eq_mul_div,le_div_iff₀ a]
  linarith

end
end TargetStressTransfer

#print axioms TargetStressTransfer.changeBy
#print axioms TargetStressTransfer.outside
#print axioms TargetStressTransfer.across
