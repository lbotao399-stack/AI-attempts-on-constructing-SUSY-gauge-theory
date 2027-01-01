import TargetLocalPairMass.Geometry

/-! The same physical radius works in both directions by using the smooth tests at two fixed widths. -/

namespace TargetLocalPairMass
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
variable {a d h : ℝ} (β : ℝ) (hc : IsCutoff c)
def ballSum (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (d h : ℝ) : ℝ :=
  rawWindow (N := N) β hc (hard d h a)

theorem ball_nonneg (N : ℕ+) (a d h : ℝ) : 0 ≤ ballSum N a β hc d h := by
  apply rawWindow_nonneg
  intro x y
  unfold hard
  split <;> norm_num

theorem ball_lower (N : ℕ+) (a : ℝ) (hd : 0 < d) (hh : 0 < h) :
    ballSum N a β hc d h ≤ (literal N a β c hc (mask hd hh)).re +
      3 * (Fintype.card (Paper.Lattice N) : ℝ) *
        (12 * (Fintype.card (Paper.Lattice N) : ℝ) + 2 * ‖oddMass N β c‖) := by
  rw [pullback β hc]
  exact (rawWindow_mono β hc _ (hard_inner hd hh a)).trans
    (coarse_costs β hc _ (soft_range hd hh a)).2

theorem ball_upper (N : ℕ+) (a : ℝ) (hd : 0 < d) (hh : 0 < h) :
    (literal N a β c hc (mask hd (show 0 < h/13 by positivity))).re ≤
      ballSum N a β hc d h + 18 * (Fintype.card (Paper.Lattice N) : ℝ)^2 := by
  have g : 0 < h/13 := by positivity
  rw [pullback β hc]
  refine (coarse_costs β hc _ (soft_range hd g a)).1.trans (add_le_add_left ?_ _)
  have r := rawWindow_mono (N := N) β hc _ (hard_outer hd g a)
  rw [show 13*(h/13)=h by ring] at r
  exact r

theorem ball_cut (N : ℕ+) (a : ℝ) {h : ℝ} (hd : 0 < d) (hh : 0 < h)
    {B : ℝ} (v : (Fintype.card (Paper.Lattice N) : ℝ) ≤ B)
    (u : ballSum N a β hc d h ≤ B^2) :
    (literal N a β c hc (mask hd (show 0 < h/13 by positivity))).re ≤ (5*B)^2 := by
  have m := ball_upper β hc N a hd hh
  have p := pow_le_pow_left₀ (by positivity : 0 ≤ (Fintype.card (Paper.Lattice N) : ℝ)) v 2
  nlinarith [sq_nonneg B]

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.ballSum
#print axioms TargetLocalPairMass.ball_nonneg
#print axioms TargetLocalPairMass.ball_lower
#print axioms TargetLocalPairMass.ball_upper
#print axioms TargetLocalPairMass.ball_cut
