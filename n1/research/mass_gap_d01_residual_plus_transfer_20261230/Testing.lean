import MassLift.FixedPeriod
import LatticeDag.Compact
import LatticeDag.XiSymmetry

/-! Ordered probes of the selected Schwinger functional. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.Compact
open LatticeGap.Xi (IterLim)
open LatticeDag.Xi (Tiny tiny_of_iterLim)
variable {tr : Trajectory} {P : Programme}

theorem tiny_stages {F : ℕ → ℕ → ℂ} :
    Tiny F ↔ Tendsto (fun p : ℕ × ℕ => F p.1 p.2) stages (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  simp only [dist_zero_right]
  exact Iff.rfl

theorem staged_limit {F : ℕ → ℕ → ℂ} {c : ℂ} (h : IterLim F c) :
    Tendsto (fun p : ℕ × ℕ => F p.1 p.2) stages (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  simp only [dist_eq_norm]
  exact tiny_of_iterLim h

theorem selected {R : Renormalization tr} (s : Selection R)
    {k : ℕ} (V : Fin k → Label) {f : Fin k → Test} (hf : TimeOrdered f) :
    IterLim (fun i N => R.corr (s.p i) (s.c N) V f) (s.S k V f) := by
  obtain ⟨box, h⟩ := s.limit
  exact ⟨fun i => box i k V f, (h k V f hf).1, (h k V f hf).2⟩

/-- A single slot, with no support condition at finite cutoff. -/
def slot (R : Renormalization tr) (i N : ℕ) {k : ℕ} (V : Fin k → Label)
    (f : Fin k → Test) (a : Fin k) : Label →ₗ[ℂ] ℂ where
  toFun x := R.corr i N (Function.update V a x) f
  map_add' := corr_add_left R i N V f a
  map_smul' := corr_smul_left R i N V f a

structure Probe where
  W : Label
  f : Test
  g : Test
  ordered : TimeOrdered ![f, g]

def back (R : Renormalization tr) (i N : ℕ) (j : Probe) :=
  slot R i N ![j.W, 0] ![j.f, j.g] 1

theorem back_apply (R : Renormalization tr) (i N : ℕ) (j : Probe) (V : Label) :
    back R i N j V = R.corr i N ![j.W, V] ![j.f, j.g] := by
  have e : Function.update ![j.W, 0] 1 V = ![j.W, V] := by
    funext a
    fin_cases a <;> simp
  exact congrArg (fun v => R.corr i N v ![j.f, j.g]) e

theorem tested {R : Renormalization tr} (s : Selection R) (j : Probe) (V : Label) :
    Tendsto (fun p : ℕ × ℕ => back R (s.p p.1) (s.c p.2) j V) stages
      (𝓝 (s.S 2 ![j.W, V] ![j.f, j.g])) := by
  simp only [back_apply]
  exact staged_limit (selected s _ j.ordered)

/-- Linearity follows from the lattice selections alone. -/
def measurement {R : Renormalization tr} (s : Selection R) (j : Probe) : Label →ₗ[ℂ] ℂ where
  toFun V := s.S 2 ![j.W, V] ![j.f, j.g]
  map_add' V W := by
    letI := stages_inhabited
    exact tendsto_nhds_unique (tested s j (V + W)) (by
      simp only [map_add]
      exact (tested s j V).add (tested s j W))
  map_smul' c V := by
    letI := stages_inhabited
    exact tendsto_nhds_unique (tested s j (c • V)) (by
      simp only [map_smul, RingHom.id_apply, smul_eq_mul]
      exact (tested s j V).const_mul c)

#print axioms MassLift.tiny_stages
#print axioms MassLift.staged_limit
#print axioms MassLift.selected
#print axioms MassLift.slot
#print axioms MassLift.Probe
#print axioms MassLift.back
#print axioms MassLift.back_apply
#print axioms MassLift.tested
#print axioms MassLift.measurement

end MassLift
end
