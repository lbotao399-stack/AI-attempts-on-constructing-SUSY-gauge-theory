import SelectedSector.ChargeRows

/-! Vacuum energy (21), Physical charges (6) and Short distance (22). Use a single bilinear pairing in the averaged time-spin channel. The external derivative of the bilinear acts with a minus sign on its profile. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit LatticeDag.Energy Metric
open LatticeGap.Xi

structure BilinearProbe where
  V : Label
  W : Mark
  g : Test
  inner : Test
  middle : Test
  outer : Test
  detector : Test
  spin : Fin 2
  compact : HasCompactSupport g
  first : Plateau inner g
  second : Plateau middle inner
  third : Plateau outer middle
  apart : HasCompactSupport W.2 ∧ Disjoint (tsupport W.2) (tsupport outer)
  reflect : HasCompactSupport detector ∧ Disjoint (tsupport detector) (tsupport (reflT 0 detector))

variable {tr : Trajectory} {D : Notes tr}

def BilinearProbe.derivative (p : BilinearProbe) (D : Notes tr) (i N : ℕ) :=
  -(wordVal D.R D.z i N [(p.V,partialT 0 p.g),p.W]).re

def BilinearProbe.detectorRead (p : BilinearProbe) (U : Fin 4 → TimeCurrent D)
    (Y : CurrentRow U) (i N : ℕ) (ν : Fin 4) (j : Fin (U ν).count) : ℂ :=
  ∑ μ, ∑ k, star (Y μ p.spin k) * wordVal D.R D.z i N
    ([((U ν).label p.spin j,partialT ν p.detector)] ++
      reflW D.θ 0 [((U μ).label p.spin k,partialT μ p.detector)])

def BilinearProbe.divergence (p : BilinearProbe) (U : Fin 4 → TimeCurrent D)
    (X Y : CurrentRow U) (i N : ℕ) : ℂ :=
  readRow U X p.spin (p.detectorRead U Y i N)

def BilinearProbe.product (p : BilinearProbe) (U : Fin 4 → TimeCurrent D)
    (f : Test) (α : Fin 2) (ν μ : Fin 4) (j : Fin (U ν).count) (k : Fin (U μ).count) : Word :=
  [(D.θ 0 ((U ν).label α j),partialT ν f),((U μ).label α k,partialT μ p.middle),
    (p.V,p.g),p.W]

def BilinearProbe.kernel (p : BilinearProbe) (U : Fin 4 → TimeCurrent D)
    (i N : ℕ) : OrderedKernel U := fun α ν μ j k =>
  (if ν = 0 then -1 else 1) / 2 *
    (wordVal D.R D.z i N (p.product U p.outer α ν μ j k) -
      wordVal D.R D.z i N (p.product U p.inner α ν μ j k))

def BilinearProbe.nested (p : BilinearProbe) (U : Fin 4 → TimeCurrent D)
    (X Y : CurrentRow U) (i N : ℕ) : ℂ :=
  rowPair U X Y (p.kernel U i N)

#print axioms XuGap.SelectedSector.BilinearProbe
#print axioms XuGap.SelectedSector.BilinearProbe.derivative
#print axioms XuGap.SelectedSector.BilinearProbe.detectorRead
#print axioms XuGap.SelectedSector.BilinearProbe.divergence
#print axioms XuGap.SelectedSector.BilinearProbe.product
#print axioms XuGap.SelectedSector.BilinearProbe.kernel
#print axioms XuGap.SelectedSector.BilinearProbe.nested
end XuGap.SelectedSector
