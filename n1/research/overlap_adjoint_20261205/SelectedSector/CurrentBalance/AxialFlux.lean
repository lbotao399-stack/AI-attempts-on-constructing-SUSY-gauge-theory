import SelectedSector.TraceWords

/-! Take the two diagonal spin components of the time-current response. The conjugate current is built by the time reflection with the sign of its vector component. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open GoT LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr} {i N : ℕ}

structure FluxTest where
  f : Test
  g : Test
  compact : HasCompactSupport g
  plateau : Plateau f g
  one : (∫ x, g x) = 1

variable (U : Fin 4 → TimeCurrent D) (q : FluxTest)

def fluxWord (ν : Fin 4) (α : Fin 2) (j : Fin (U ν).count) (k : Fin (U 0).count) : Word :=
  [(D.θ 0 ((U ν).label α j),LatticeGap.Xi.partialT ν q.f),((U 0).label α k,q.g)]

def fluxCoefficient (ν : Fin 4) (α : Fin 2) (j : Fin (U ν).count) (k : Fin (U 0).count) : ℂ :=
  (if ν = 0 then -1 else 1) * star ((U ν).coeff α j) * (U 0).coeff α k / 2

def readFlux (v : Word → ℂ) : ℝ :=
  (∑ α, ∑ ν, ∑ j, ∑ k, fluxCoefficient U ν α j k * v (fluxWord U q ν α j k)).re

def readFluxA (i N : ℕ) := readFlux U q (wordVal D.R D.z i N)

def readFluxP (i N : ℕ) := readFlux U q (periodicWord D i N)

def traceGap (D : Notes tr) (θ : Label) (i N : ℕ) :=
  weightedDifference tr i N (traceA D θ i N) (traceP D θ i N)

def plaquetteGap (tr : Trajectory) (i N : ℕ) :=
  weightedDifference tr i N (plaquetteMeanA tr i N) (plaquetteMeanP tr i N)

def fluxGap (i N : ℕ) :=
  weightedDifference tr i N (readFluxA U q i N) (readFluxP U q i N)

theorem fluxWord_time (α : Fin 2) (j k : Fin (U 0).count) :
    fluxWord U q 0 α j k = reflW D.θ 0
      [((U 0).label α j,reflT 0 (LatticeGap.Xi.partialT 0 q.f))] ++ [((U 0).label α k,q.g)] := by
  simp [fluxWord,reflW,reflM,reflT_reflT]

#print axioms XuGap.SelectedSector.FluxTest
#print axioms XuGap.SelectedSector.fluxWord
#print axioms XuGap.SelectedSector.fluxCoefficient
#print axioms XuGap.SelectedSector.readFlux
#print axioms XuGap.SelectedSector.readFluxA
#print axioms XuGap.SelectedSector.readFluxP
#print axioms XuGap.SelectedSector.traceGap
#print axioms XuGap.SelectedSector.plaquetteGap
#print axioms XuGap.SelectedSector.fluxGap
#print axioms XuGap.SelectedSector.fluxWord_time
end XuGap.SelectedSector
