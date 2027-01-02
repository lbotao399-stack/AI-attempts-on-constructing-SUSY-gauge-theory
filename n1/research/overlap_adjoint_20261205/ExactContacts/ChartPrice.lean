import ExactContacts.ChartWindow

/-!
# A fixed per-site gauge lower bound on all real slices
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open MeasureTheory XuGap.MagneticGrid Marked
variable {R β : ℝ} {u : SU2}
open LatticeMove (plaq)
open XuGap.ActualU1WilsonFrameU01 (advancePerm)
attribute [local instance] linkProb
variable {n : ℕ} [NeZero n] {l j : Link n} {s : Finset (Link n)}
open LatticeGap
variable {K : ℝ}
variable {U V : Config n} {r ρ a c L : ℝ}

def sliceCost (K ρ : ℝ) := (Real.exp (-((2*K+16*ρ)^2/2))*capPrice)^6

theorem sliceCost_pos (K ρ : ℝ) : 0 < sliceCost K ρ :=
  pow_pos (mul_pos (Real.exp_pos _) cap_positive) _

theorem chart_positive_weight (e : K*(n:ℝ)⁻¹^2 ≤ 1/1920) (q : 0 ≤ β) (v : chartSide V K) :
    0 < twistedGauge β V :=
  (gaugeFloor_pos n β K).trans_le (gauge_margin q (e.trans (by norm_num)) v)

theorem slice_price (k : 0 ≤ K) (h : 0 < ρ) (l : 16*ρ ≤ 1/1920)
    (e : K*(n:ℝ)⁻¹^2 ≤ 1/1920) (q : 0 ≤ β) (b : β ≤ R^2)
    (y : 1 ≤ R) (d : R ≤ 2*(n:ℝ)^2) (v : chartSide V K)
    (a : U ∈ patch V (4*(ρ/R))) :
    Real.exp β^(6*n^4)*sliceCost K ρ^(n^4) ≤ twistedGauge β U := by
  have t := zero_lt_one.trans_le y
  have f := expanded_price (ρ:=ρ) y d k
  have u : (K+4*(4*(ρ/R)*n)*n)*(n:ℝ)⁻¹^2 ≤ 1/960 := by
    rw [lift_chord]
    linarith only [e,l,radius_le y h]
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos _
  rw [←mul_div_cancel_right₀ (4*(ρ/R)) hn.ne'] at a
  refine le_trans ?_ (gauge_margin q u (expanded_chart v a))
  rw [gaugeFloor,lift_chord,sliceCost,←pow_mul,←mul_pow,←mul_assoc,←Real.exp_add]
  refine pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le cap_positive.le)
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) cap_positive.le) _
  have m := pow_le_pow_left₀ (by positivity) f 2
  rw [mul_pow] at m
  linarith only [m,mul_le_mul_of_nonneg_right b (sq_nonneg (K*(n:ℝ)⁻¹^2+16*(ρ/R)))]

end ExactContacts.Radial
