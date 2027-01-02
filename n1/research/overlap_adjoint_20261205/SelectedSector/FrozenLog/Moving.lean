import FrozenLog.Ambient

/-! Each positive derivative of a moving group pair supplies the scale t. The scalar gate and radial factor are differentiated together with the full binomial multiplicities. -/
namespace XuGap.FrozenLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open PatchGap (rot coord)
open HeldChart (link lie logarithm)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {a b : Fin 3 → ℝ} {c t : ℝ}

open HeldChart (speed)
open WickJets (priced)
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : ℕ} {x : E} {A B D P Q : ℝ} {f : E → F} {g : E → G}

variable (p : Profile)
variable {V U : E → SU2} {D₀ : ℝ}

def cost (K : ℕ) (hc : 0 < c) := gateCost p K * clipCost p K hc
def slope (K : ℕ) := 1 + (2+(K.factorial:ℝ)*(HeldChart.control K).choose)

theorem cost_nn (K : ℕ) (hc : 0 < c) : 0 ≤ cost p K hc :=
  mul_nonneg (gateCost_nn p K) (clipCost_nn p K hc)

theorem slope_nn (K : ℕ) : 0 ≤ slope K := by
  have h := zero_le_one.trans (HeldChart.control K).choose_spec.large
  unfold slope
  positivity

theorem read_speed (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)
    (v : speed K x t D (matrices U V)) :
    speed K x t (HeldChart.rate K (HeldChart.control K).choose D)
      (HeldChart.read ∘ matrices U V) := by
  have h := (HeldChart.control K).choose_spec
  exact v.post ht lt hd
    (HeldChart.read_smooth.of_le (WithTop.coe_le_coe.mpr (show (K:ℕ∞) ≤ ⊤ from le_top)))
    (zero_le_one.trans h.large) (h.log (U x) (V x))

theorem moving (hc : 0 < c) (ht : 0 < t) (lt : t ≤ 1) (hd : 0 ≤ D)
    (v : speed K x t D (fun w => fundamental (U w)))
    (w : speed K x t D (fun w => fundamental (V w))) :
    priced K x (slope K*D) (t*cost p K hc) (fun u => relative p c t (U u) (V u)) := by
  have m : speed K x t D (matrices U V) := pair v w
  have r := HeldChart.nonnegative (HeldChart.control K).choose_spec hd
  have k := multiply (gate_price p lt hd m)
    (radial_price p hc ht r (read_speed ht.le lt hd m))
  rw [show slope K * D = D + HeldChart.rate K (HeldChart.control K).choose D by
      rw [slope,add_mul,one_mul,HeldChart.rate],
    cost,mul_left_comm t,show (fun u => relative p c t (U u) (V u)) =
      (fun u => (pairGate p ∘ matrices U V) u •
        radial p c t ((HeldChart.read ∘ matrices U V) u)) from funext (pair_law p _ _ _ _)]
  exact k

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.cost
#print axioms XuGap.FrozenLog.slope
#print axioms XuGap.FrozenLog.cost_nn
#print axioms XuGap.FrozenLog.slope_nn
#print axioms XuGap.FrozenLog.read_speed
#print axioms XuGap.FrozenLog.moving
