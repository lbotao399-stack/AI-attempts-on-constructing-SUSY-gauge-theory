import SelectedSector.BilinearProbe

/-! Use the level spacing, the curvature factor and the gluino factor in Physical charges (9). The derivative test has two bilinears. It carries four gluino factors and one power of the spacing. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit LatticeDag.Energy Metric
open LatticeGap.Xi

structure ProbeScale where
  spacing : ℝ
  curvature : ℝ
  gluino : ℝ
  mesh : 0 < spacing
  gauge : 0 < curvature
  fermion : 0 < gluino

def ProbeScale.wave (r : ProbeScale) :=
  r.spacing⁻¹ * (r.curvature^2)⁻¹ * (r.gluino^2)⁻¹

def ProbeScale.bilinear (r : ProbeScale) := r.spacing*r.gluino^4

theorem ProbeScale.positive (r : ProbeScale) : 0 < r.wave ∧ 0 < r.bilinear := by
  have h := r.mesh
  have f := r.fermion
  have g := r.gauge
  unfold wave bilinear
  constructor <;> positivity

variable {tr : Trajectory} {D : Notes tr} {U : Fin 4 → TimeCurrent D}
    {s t : ℂ} {X Y : CurrentRow U}

def ProbeScale.read (r : ProbeScale) (p : BilinearProbe) (U : Fin 4 → TimeCurrent D)
    (X Y : CurrentRow U) (i N : ℕ) : ℂ :=
  ((r.bilinear/r.wave:ℝ):ℂ) * p.nested U X Y i N

theorem ProbeScale.mixed (r : ProbeScale) (p : BilinearProbe) (i N : ℕ)
    (h : currentRow U = s • X + t • Y) :
    r.wave * mixedRead s t (r.read p U X X i N) (r.read p U X Y i N)
        (r.read p U Y X i N) (r.read p U Y Y i N) =
      r.bilinear * (p.nested U (currentRow U) (currentRow U) i N).re := by
  unfold read BilinearProbe.nested
  rw [rowPair_expand h]
  let A := rowPair U X X (p.kernel U i N)
  let P := rowPair U X Y (p.kernel U i N)
  let Q := rowPair U Y X (p.kernel U i N)
  let R := rowPair U Y Y (p.kernel U i N)
  have factor (b : ℝ) : mixedRead s t (b*A) (b*P) (b*Q) (b*R) =
      b * mixedRead s t A P Q R := by
    unfold mixedRead
    rw [←Complex.re_ofReal_mul]
    apply congrArg Complex.re
    ring
  rw [factor,←mul_assoc,mul_div_cancel₀ _ r.positive.1.ne']

#print axioms XuGap.SelectedSector.ProbeScale
#print axioms XuGap.SelectedSector.ProbeScale.wave
#print axioms XuGap.SelectedSector.ProbeScale.bilinear
#print axioms XuGap.SelectedSector.ProbeScale.positive
#print axioms XuGap.SelectedSector.ProbeScale.read
#print axioms XuGap.SelectedSector.ProbeScale.mixed
end XuGap.SelectedSector
