import MassBridge.PlaneMatrix

/-! Move the nonnegative form to the exact coordinate plane at fixed physical period. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords ThermalWords BoundaryWords
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {U : Config n}
variable {β u m s r t η : ℝ} {a : Fin 4} {d : ℕ}
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open LatticeMove
variable {M : ℕ → ℝ} {K : Label → ℕ} {V : Label} {b j : ℕ}
open GoT
variable {w p q : Word} {A B L : SeriesWord} {j' : ℕ}

theorem coordinate_form (f : Floor tr i) (p : NumberData D z) (s : ScalarPowers tr z i)
    (v : Conventions D) (hd : 0 < δ) (hw : ∀ j, Strict tr i μ δ D.G (W j))
    (e : FaceEstimate D i μ W) (c : Fin k → ℂ) (hη : 0 < η) :
    ∀ᶠ N in atTop, CloseForm (full D i N μ W) c η := by
  have y := price_nonneg c
  let r := min 1 (η / (2*price c+2))
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  have ht : (2*price c+2)*r ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [placed_form f p s hd hw e c hr (min_le_left _ _),
    plane_matrix f p s v hd hw 1,tr.a_lim.eventually (gt_mem_nhds hr)] with N w b a
  obtain ⟨t,h,d⟩ := w
  refine ⟨t,h,(norm_sub_le_norm_sub_add_norm_sub _ (quadratic c (placed D i N μ W)) _).trans ?_⟩
  have q : ∀ x y, ‖full D i N μ W x y - placed D i N μ W x y‖ ≤ r :=
    fun x y => (b x y).trans (by simpa only [pow_one] using a.le)
  exact (add_le_add (form_cost c q) d).trans (by linarith only [ht])

def FaceCondition (D : Notes tr) (i : ℕ) : Prop :=
  ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
    (∀ j, Strict tr i μ δ D.G (W j)) → FaceEstimate D i μ W

def MassivePeriod (D : Notes tr) (i : ℕ) : Prop :=
  ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
    (∀ j, Strict tr i μ δ D.G (W j)) → ∀ (c : Fin k → ℂ) (η : ℝ), 0 < η →
      ∀ᶠ N in atTop, CloseForm (full D i N μ W) c η

theorem massive_period (f : Floor tr i) (p : NumberData D z) (s : ScalarPowers tr z i)
    (v : Conventions D) (e : FaceCondition D i) : MassivePeriod D i :=
  fun μ δ hd k W hw c _ hη => coordinate_form f p s v hd hw (e μ δ hd k W hw) c hη

#print axioms MassBridge.coordinate_form
#print axioms MassBridge.FaceCondition
#print axioms MassBridge.MassivePeriod
#print axioms MassBridge.massive_period

end MassBridge
end
