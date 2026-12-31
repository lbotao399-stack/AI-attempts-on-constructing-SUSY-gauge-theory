import BoundaryWords.FastMatrix

/-! The separate translation hypothesis drops out under the reference and subtraction bounds. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {r m η : ℝ}

variable {M : ℕ → ℝ} {K : Label → ℕ} {b l : ℕ}

def PowerTest (D : Notes tr) (z : Constants) : Prop :=
  ∀ᶠ i in atTop, ScalarPowers tr z i ∧ (∃ M,Reference tr i M) ∧
    ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
      (∀ j, Strict tr i μ δ D.G (W j)) → SeaDirection D i μ W

theorem reflection_of_power (p : NumberData D z) (v : Conventions D)
    (h : PowerTest D z) : ReflectionPositiveO D := by
  filter_upwards [h] with i hi μ δ hd k W hw c η he
  obtain ⟨s,⟨M,q⟩,t⟩ := hi
  obtain ⟨r,hr,h1,hb⟩ := small_scale he (show 0 ≤ 2*price c from
    mul_nonneg (by norm_num) (price_nonneg c))
  filter_upwards [fast_unshift v p q s hd (W:=W) hw hr,(t μ δ hd k W hw).shifted p hd hw c hr h1]
    with N hu hn
  obtain ⟨a,ha,he'⟩ := hn
  refine ⟨a,ha,?_⟩
  change ‖quadratic c (actualMatrix D i N μ W) - a‖ ≤ η
  refine (norm_sub_le_norm_sub_add_norm_sub _ (quadratic c (shiftMatrix D i N μ W)) _).trans
    ((add_le_add (form_cost c hu) he').trans ?_)
  linarith

#print axioms BoundaryWords.PowerTest
#print axioms BoundaryWords.reflection_of_power

end BoundaryWords
end
