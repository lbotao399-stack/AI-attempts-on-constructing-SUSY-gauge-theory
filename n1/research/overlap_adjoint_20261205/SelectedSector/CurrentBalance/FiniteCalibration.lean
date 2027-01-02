import SelectedSector.BilinearScale

/-! A finite list of actual mass-zero words at one common cutoff. No vacuum-energy or sign assumption occurs in these tests. The zero scalar in a current insertion is handled separately by the filled-cell argument. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit LatticeDag.Energy Metric
open LatticeGap.Xi

variable {tr : Trajectory} {D : Notes tr}

def BilinearProbe.fits (p : BilinearProbe) (tr : Trajectory) (i : ℕ) : Prop :=
  ∀ f ∈ [p.g,p.inner,p.middle,p.outer,p.W.2,p.detector,reflT 0 p.detector],
    ∀ x ∈ tsupport f, ∀ μ, |x μ| < tr.side i/2

structure ChargeProbe (U : Fin 4 → TimeCurrent D) (i : ℕ) where
  p : BilinearProbe
  fits : p.fits tr i
  level : ProbeScale
  X : CurrentRow U
  Y : CurrentRow U
  s : ℂ
  t : ℂ
  matching : currentRow U = s • X + t • Y
  B : ℝ
  z : ℝ
  size : 2 ≤ B
  free : 0 < z

variable {U : Fin 4 → TimeCurrent D} {i N : ℕ} {a : ℝ}

def ChargeProbe.atCutoff (u : ChargeProbe U i) (a : ℝ) (N : ℕ) : Prop :=
  let dT := u.p.divergence U u.Y u.Y i N
  let dS := u.p.divergence U u.X u.Y i N
  let current := u.p.divergence U (currentRow U) u.Y i N
  let Z := u.level.bilinear * u.p.derivative D i N
  let A := u.level.read u.p U u.X u.X i N
  let P := u.level.read u.p U u.X u.Y i N
  let Q := u.level.read u.p U u.Y u.X i N
  let R := u.level.read u.p U u.Y u.Y i N
  0 < ‖dT‖ ∧ 4*u.B*‖dS‖ ≤ ‖dT‖ ∧ 4*u.B*‖current‖ ≤ (‖u.s‖+‖u.t‖)*‖dT‖ ∧
  |Z-u.z| ≤ u.z/4 ∧ |A.re-16*u.z| ≤ u.z ∧
  (‖P‖ ≤ u.B*u.z ∧ ‖Q‖ ≤ u.B*u.z ∧ ‖R‖ ≤ u.B*u.z) ∧
  |a*Z - u.level.bilinear * (u.p.nested U (currentRow U) (currentRow U) i N).re| ≤
    u.level.wave * (‖u.s‖^2+‖u.t‖^2) * u.z

theorem ChargeProbe.lower (u : ChargeProbe U i) (h : u.atCutoff a N) :
    8*u.level.wave*‖u.s‖^2 ≤ a ∧
    6*u.level.wave*(‖u.s‖^2+‖u.t‖^2) ≤ a := by
  obtain ⟨det,cons,res,deriv,lead,mix,err⟩ := h
  unfold BilinearProbe.divergence at res
  rw [readRow_expand u.matching] at res
  rw [←u.level.mixed u.p i N u.matching] at err
  rw [abs_le] at lead deriv
  apply ProbeTests.lower (dS := u.p.divergence U u.X u.Y i N)
    (dT := u.p.divergence U u.Y u.Y i N)
    (B := u.B) (Z := u.level.bilinear * u.p.derivative D i N) (z := u.z)
    (A := u.level.read u.p U u.X u.X i N) (P := u.level.read u.p U u.X u.Y i N)
    (Q := u.level.read u.p U u.Y u.X i N) (R := u.level.read u.p U u.Y u.Y i N)
  exact ⟨u.size,u.free,u.level.positive.1,det,cons,res,
    ⟨by linarith only [deriv.1,u.free],by linarith only [deriv.2]⟩,
    by linarith only [lead.1],mix,err⟩

#print axioms XuGap.SelectedSector.BilinearProbe.fits
#print axioms XuGap.SelectedSector.ChargeProbe
#print axioms XuGap.SelectedSector.ChargeProbe.atCutoff
#print axioms XuGap.SelectedSector.ChargeProbe.lower
end XuGap.SelectedSector
