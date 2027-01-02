import OrderedLinks.Motion
import SourceWeights.Displacement

/-! Use a weighted chart on all coarse links with its origin at the endpoint being estimated. The pullback is exact on one common neighborhood. -/
namespace XuGap.OrderedLinks
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open LocalRows (tau tau_nn tau_one linkCost)
open HeldChart (link logarithm left speed)
open FrozenLog (angular)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m N P : ℕ} [NeZero m] {t D W : ℝ}
    {x : Site m} {o : ActualNativeFaceSelectorBall851.Site m} {e : Link m}
    {L : List (Link m → E →L[ℝ] (Fin 3 → ℝ))} {V : Config m}

def directions (P : ℕ) (x : Site m) (e : Link m) :
    (Link m → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  tau P (anchor x) e.1 • ContinuousLinearMap.proj e

theorem directions_le (P : ℕ) (x : Site m) (e : Link m) :
    ‖directions P x e‖ ≤ 1 * tau P (anchor x) e.1 := by
  have nn : 0 ≤ tau P (anchor x) e.1 := tau_nn
  rw [directions,norm_smul,Real.norm_eq_abs,abs_of_nonneg nn,one_mul]
  refine mul_le_of_le_one_right nn (ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_)
  intro y
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mp le_rfl e

def change (P : ℕ) (x : Site m) (L : List (Link m → E →L[ℝ] (Fin 3 → ℝ)))
    (t : ℝ) (y : E) (e : Link m) :=
  (tau P (anchor x) e.1)⁻¹ • (t⁻¹ • logarithm (fundamental (word L t y e)))

theorem zero : change P x L t 0 = 0 := by
  funext e
  simp only [change,start,show logarithm (fundamental 1) = 0 from HeldChart.log_one,
    smul_zero,Pi.zero_apply]

theorem realization (ht : 0 < t) :
    left (directions P x) V t ∘ change P x L t =ᶠ[𝓝 0] ordered L V t := by
  filter_upwards [agree (L := L) ht] with y hy
  funext e
  change link (t • (tau P (anchor x) e.1 • ((tau P (anchor x) e.1)⁻¹ •
    (t⁻¹ • logarithm (fundamental (word L t y e)))))) * V e = word L t y e * V e
  rw [smul_inv_smul₀ (zero_lt_one.trans_le tau_one).ne',hy]

theorem at_center (P : ℕ) (x : Site m) : tau P (anchor x) x = 1 := by
  simp [tau,OccupiedCover.distance_self]

theorem move (P : ℕ) (o : ActualNativeFaceSelectorBall851.Site m) (x y : Site m) :
    tau P o y ≤ tau P o x * tau P (anchor x) y := by
  have h := SourceWeights.weight_move (P := P) (o := o) (y := x) (b := y)
  rw [SourceWeights.dist_swap] at h
  exact h

end
end XuGap.OrderedLinks
#print axioms XuGap.OrderedLinks.directions
#print axioms XuGap.OrderedLinks.directions_le
#print axioms XuGap.OrderedLinks.change
#print axioms XuGap.OrderedLinks.zero
#print axioms XuGap.OrderedLinks.realization
#print axioms XuGap.OrderedLinks.at_center
#print axioms XuGap.OrderedLinks.move
