import BoundaryWords.AreaCost
import BoundaryWords.FaceLower
import BoundaryWords.LogTest
import BoundaryWords.FiniteFace

/-! The insertion used for the connected estimate occupies only a vanishing physical strip on each fixed logarithmic schedule. -/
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
variable {c : Fin k → ℂ} {ε : ℝ}

def atTime (D : Notes tr) (i : ℕ) (μ : Fin 4) (W : Fin k → Word)
    (c : Fin k → ℂ) (l N : ℕ) :=
  impact (μ-1) (tr.β i N) (heatTime tr l N) (depthFor (heatTime tr l N)) (packets D i N μ W) c

def atFace (tr : Trajectory) (i : ℕ) (μ : Fin 4) (l N : ℕ) :=
  surface (μ-1) (n:=tr.size i N) (heatTime tr l N) (depthFor (heatTime tr l N))

theorem time_probe (hn : EvenBox (tr.size i N)) (D : Notes tr) (μ : Fin 4)
    (W : Fin k → Word) (c : Fin k → ℂ) (l : ℕ) : LinearProbe (atTime D i μ W c l N) :=
  impact_probe hn (fun x y => packet_good D i N μ (W x) (W y)) _ _ _ _ _

theorem local_insertion (tr : Trajectory) (i : ℕ) (μ : Fin 4) (l : ℕ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∃ R : ℕ, tr.a N * R < ε ∧
      ∀ U V : Config (tr.size i N), alongFaces (μ-1) R U V →
        atFace tr i μ l N U = atFace tr i μ l N V := by
  filter_upwards [(shrinking tr l).eventually (gt_mem_nhds e)] with N q
  exact ⟨stripRadius tr l N,q,fun _ _ h => strip_local h _⟩

theorem log_impact (D : Notes tr) (i : ℕ) (μ : Fin 4) (W : Fin k → Word)
    (c : Fin k → ℂ) (l N : ℕ) :
    logResponse D i μ W c l N = atTime D i μ W c l N (atFace tr i μ l N) := rfl

#print axioms BoundaryWords.atTime
#print axioms BoundaryWords.atFace
#print axioms BoundaryWords.time_probe
#print axioms BoundaryWords.local_insertion
#print axioms BoundaryWords.log_impact

end BoundaryWords
end
