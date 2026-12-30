import SelectedSector.AxialFlux
import SelectedSector.SmallMesh

/-! Place two concentric smooth profiles at the centre of the positive cell. The inner test has integral one. The other is one near its support. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit LatticeDag.Energy Metric
open LatticeGap.Xi

def cellCentre (q : ℕ) : E4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun _ => smallSide q / 2

def cellOuter (q : ℕ) : ContDiffBump (cellCentre q) :=
  ⟨smallSide q/8,smallSide q/4,by linarith [smallSide_pos q],by linarith [smallSide_pos q]⟩

def cellInner (q : ℕ) : ContDiffBump (cellCentre q) :=
  ⟨smallSide q/32,smallSide q/16,by linarith [smallSide_pos q],by linarith [smallSide_pos q]⟩

def cellPlateau (q : ℕ) : Test :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
    ((cellOuter q).hasCompactSupport.toSchwartzMap (cellOuter q).contDiff)

def cellMassTest (q : ℕ) : Test :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
    (((cellInner q).hasCompactSupport_normed (μ := volume)).toSchwartzMap (cellInner q).contDiff_normed)

theorem support_real_test {g : Test} {f : E4 → ℝ} (h : ∀ x, g x = f x) :
    tsupport g = tsupport f := by
  apply congrArg closure
  exact Set.ext fun x => by rw [Function.mem_support,Function.mem_support,h,Complex.ofReal_ne_zero]

theorem support_mass (q : ℕ) :
    tsupport (cellMassTest q) = closedBall (cellCentre q) (smallSide q/16) := by
  rw [support_real_test (f := (cellInner q).normed volume) (fun _ => rfl),
    ContDiffBump.tsupport_normed_eq]
  rfl

theorem support_plateau (q : ℕ) :
    tsupport (cellPlateau q) = closedBall (cellCentre q) (smallSide q/4) := by
  rw [support_real_test (f := cellOuter q) (fun _ => rfl), ContDiffBump.tsupport_eq]
  rfl

theorem one_inner (q : ℕ) {x : E4} (hx : x ∈ ball (cellCentre q) (smallSide q/8)) :
    cellPlateau q x = 1 := by
  change ((cellOuter q) x : ℂ) = 1
  rw [(cellOuter q).one_of_mem_closedBall (ball_subset_closedBall hx),Complex.ofReal_one]

def cellFlux (q : ℕ) : FluxTest where
  f := cellPlateau q
  g := cellMassTest q
  compact := by
    rw [HasCompactSupport,support_mass]
    exact isCompact_closedBall _ _
  plateau := by
    refine ⟨?_,ball (cellCentre q) (smallSide q/8),isOpen_ball,?_,fun _ => one_inner q⟩
    · rw [HasCompactSupport,support_plateau]
      exact isCompact_closedBall _ _
    · rw [support_mass]
      exact closedBall_subset_ball (by linarith [smallSide_pos q])
  one := by
    change (∫ x, ((cellInner q).normed volume x : ℂ)) = 1
    rw [integral_complex_ofReal,ContDiffBump.integral_normed,Complex.ofReal_one]

#print axioms XuGap.SelectedSector.cellCentre
#print axioms XuGap.SelectedSector.cellOuter
#print axioms XuGap.SelectedSector.cellInner
#print axioms XuGap.SelectedSector.cellPlateau
#print axioms XuGap.SelectedSector.cellMassTest
#print axioms XuGap.SelectedSector.support_real_test
#print axioms XuGap.SelectedSector.support_mass
#print axioms XuGap.SelectedSector.support_plateau
#print axioms XuGap.SelectedSector.one_inner
#print axioms XuGap.SelectedSector.cellFlux
end XuGap.SelectedSector
