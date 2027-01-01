import ThermalWords.ControlTransfer

/-! Transfer for the whole strict family. The hypotheses do not assume reflection positivity of the massless law at any cutoff. -/
noncomputable section
namespace ThermalWords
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
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N k : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open scoped ComplexOrder
variable {d : ℕ} {r : ℝ}

def LoopTest (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
    (∀ j, Strict tr i μ δ D.G (W j)) → LoopBound D i μ W

theorem LoopTest.one_sided (h : LoopTest D) (p : NumberData D z) : OneSided D := by
  filter_upwards [h] with i hi μ
  refine ⟨?_,fun δ hd k W hw => (hi μ δ hd k W hw).direction⟩
  intro δ hd x y hx hy
  have hw (j : Fin 2) : Strict tr i μ δ D.G (![x,y] j) := by
    fin_cases j
    · exact hx
    · exact hy
  obtain ⟨B,b⟩ := (hi μ δ hd 2 ![x,y] hw).bounded p hd hw
  exact ⟨B,b.mono fun N hN => hN 0 1⟩

theorem reflection_of_local (p : NumberData D z) (v : Conventions D)
    (h : LoopTest D) : ReflectionPositiveO D :=
  reflection_of_direction p v (h.one_sided p)

#print axioms ThermalWords.LoopTest
#print axioms ThermalWords.LoopTest.one_sided
#print axioms ThermalWords.reflection_of_local

end ThermalWords
end
