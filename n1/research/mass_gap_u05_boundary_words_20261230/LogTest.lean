import BoundaryWords.LogGrid
import BoundaryWords.PowerTest

/-! Only a signed upper response along arbitrarily large logarithmic heat schedules is needed, with no separate half-step assumption. -/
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

def logResponse (D : Notes tr) (i : ℕ) (μ : Fin 4) (W : Fin k → Word)
    (c : Fin k → ℂ) (l N : ℕ) :=
  (quadratic c (changes D i N μ W (heatTime tr l N) (depthFor (heatTime tr l N)))).re

def UpperResponse (D : Notes tr) (i : ℕ) (μ : Fin 4) (W : Fin k → Word) : Prop :=
  ∀ c : Fin k → ℂ, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∃ᶠ l in atTop, ∀ᶠ N in atTop, logResponse D i μ W c l N ≤ r

def LogTest (D : Notes tr) (z : Constants) : Prop :=
  ∀ᶠ i in atTop, ScalarPowers tr z i ∧ (∃ M,Reference tr i M) ∧
    ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
      (∀ j, Strict tr i μ δ D.G (W j)) → UpperResponse D i μ W

theorem UpperResponse.direction (h : UpperResponse D i μ W)
    (q : Reference tr i M) (p : Powers D i M K) : SeaDirection D i μ W := by
  intro c r hr h1
  obtain ⟨l,a,b⟩ := ((h c r hr h1).and_eventually (log_grid q p μ W hr)).exists
  filter_upwards [a,b] with N s t
  exact ⟨_,_,_,t,s⟩

theorem reflection_of_log (p : NumberData D z) (v : Conventions D)
    (h : LogTest D z) : ReflectionPositiveO D := by
  apply reflection_of_power p v
  filter_upwards [h] with i hi
  obtain ⟨s,⟨M,q⟩,f⟩ := hi
  obtain ⟨K,y⟩ := powers_of q p s
  exact ⟨s,⟨M,q⟩,fun μ δ hd k W hw => (f μ δ hd k W hw).direction q y⟩

#print axioms BoundaryWords.logResponse
#print axioms BoundaryWords.UpperResponse
#print axioms BoundaryWords.LogTest
#print axioms BoundaryWords.UpperResponse.direction
#print axioms BoundaryWords.reflection_of_log

end BoundaryWords
end
