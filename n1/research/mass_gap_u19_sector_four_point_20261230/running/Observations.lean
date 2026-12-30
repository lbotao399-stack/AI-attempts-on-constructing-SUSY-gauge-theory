import SectorRunning.Axes
import SectorRunning.Cyclic

/-! The finite table of both scales, both gaps, both bounds and the four polarizations. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open scoped Classical
variable {M : Mixture}

abbrev Index := Bool × Bool × Six × Six × Fin 4 × Bool

def expected (j : Index) : ℂ :=
  ↑(goal j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2.1)

def unpack {X : Type} (f : Index → X) (fast : Bool) : Smears X :=
  fun two p q i side => f (fast,two,p,q,i,side)

structure Batch (M : Mixture) where
  A : Axes M
  l : Levels
  r : ℕ → ℝ
  fits : ∀ n, |l.d true n / l.d false n| ≤ r n
  tests : ∀ fast n, ProfilesAt (r n) (l.d fast n)

structure Probe where
  P : PairProfile
  v : Label
  w : Label

def Batch.sample (B : Batch M) (n : ℕ) (j : Index) : Probe :=
  let (fast,two,p,q,i,side) := j
  ⟨(B.tests fast n).row two side, bra B.A (B.l.d fast n) p q i, ket B.A (B.l.d fast n) p q i⟩

def Probe.first (u : Probe) (S : Schwinger) : ℂ := S 2 ![u.v,u.w] u.P.f

def Probe.second (u : Probe) (S : Schwinger) : ℝ := (S 4 (twice u.v u.w) u.P.doubled).re

def Probe.sector {D : Decomposition M.T} (u : Probe) (K : Kernels D) : D.Λ → ℂ :=
  sectorSmear K u.P (M.read u.v) (M.read u.w)

def Fits (B : Batch M) (S : Schwinger) : Prop :=
  (∀ j, Tendsto (fun n => (B.sample n j).first S) atTop (𝓝 (expected j))) ∧
  (∀ j, Tendsto (fun n => (B.sample n j).second S) atTop (𝓝 (‖expected j‖^2)))

#print axioms SectorRunning.Index
#print axioms SectorRunning.expected
#print axioms SectorRunning.unpack
#print axioms SectorRunning.Batch
#print axioms SectorRunning.Probe
#print axioms SectorRunning.Batch.sample
#print axioms SectorRunning.Probe.first
#print axioms SectorRunning.Probe.second
#print axioms SectorRunning.Probe.sector
#print axioms SectorRunning.Fits

end SectorRunning
end
