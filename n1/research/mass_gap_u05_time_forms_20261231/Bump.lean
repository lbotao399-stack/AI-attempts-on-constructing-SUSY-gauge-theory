import TimeForms.NullWords

/-! Nonnegative localizing Schwartz tests around each of the finitely many points. -/
noncomputable section
namespace TimeForms
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {K : Set ℝ} {f : Fin k → Test} {A : Fin k → Label} {d : Fin k → ℝ}
variable {x : Fin k → E4} {ε : ℝ}

def bump (p : E4) (hε : 0 < ε) : ContDiffBump p :=
  ⟨ε/4, ε/2, by positivity, by linarith⟩

def localTest (p : E4) (hε : 0 < ε) : Test :=
  let b := bump p hε
  let g := Complex.ofReal ∘ b
  have c : HasCompactSupport g := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have s : ContDiff ℝ (↑(⊤ : ℕ∞)) g := Complex.ofRealCLM.contDiff.comp b.contDiff
  c.toSchwartzMap s

theorem localTest_value (p : E4) (hε : 0 < ε) (z : E4) :
    localTest p hε z = (bump p hε z : ℂ) := rfl

theorem localTest_one (p : E4) (hε : 0 < ε) : localTest p hε p = 1 := by
  rw [localTest_value,(bump p hε).one_of_mem_closedBall (Metric.mem_closedBall_self
    (bump p hε).rIn_pos.le), Complex.ofReal_one]

theorem localTest_support (p : E4) (hε : 0 < ε) :
    tsupport (localTest p hε) = Metric.closedBall p (ε/2) := by
  have a : support (localTest p hε) = support (bump p hε) := by
    ext z
    simp [mem_support,localTest_value]
  unfold tsupport
  rw [a]
  exact (bump p hε).tsupport_eq

theorem localTest_compact (p : E4) (hε : 0 < ε) : HasCompactSupport (localTest p hε) := by
  unfold HasCompactSupport
  rw [localTest_support]
  exact isCompact_closedBall _ _

theorem localTest_in (p : E4) (hε : 0 < ε) {z : E4} (h : z ∈ tsupport (localTest p hε)) :
    dist z p < ε := by
  rw [localTest_support,Metric.mem_closedBall] at h
  linarith

#print axioms TimeForms.bump
#print axioms TimeForms.localTest
#print axioms TimeForms.localTest_value
#print axioms TimeForms.localTest_one
#print axioms TimeForms.localTest_support
#print axioms TimeForms.localTest_compact
#print axioms TimeForms.localTest_in

end TimeForms
end
