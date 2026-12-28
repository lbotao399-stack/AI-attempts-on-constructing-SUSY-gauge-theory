import XuGap.OneLink
import XuGap.MicroscopicSinglets

/-!
# The same path differentiates all leaves, both signs and the physical rows
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {X : Type*} [TopologicalSpace X] {p : ℝ × X}
variable {n : ℕ} [NeZero n] {U : ℝ × X → Config n}
open ActualMicroscopicRowsU01

theorem physical_axis_tangent (a : Fin 3) :
    HasDerivAt (fun t => fundamental (colorArc a t)) (physicalGenerator a) 0 :=
  colorArc_tangent a

theorem LinkRegular.edgeTest (h : LinkRegular U) (x : Site n) (s : Step) :
    PathC1 (fun z => edge (U z) x s) p :=
  pathC1_ite _ (h p _) (h p _).star

theorem LinkRegular.pathTest (h : LinkRegular U) (x : Site n) (steps : List Step) :
    PathC1 (fun z => holonomy (U z) x steps) p := by
  induction steps generalizing x with
  | nil =>
    simp only [holonomy]
    exact pathC1_const _
  | cons s ss ih =>
    simp only [holonomy]
    exact (h.edgeTest x s).mul (ih _)

theorem LinkRegular.cloverTest (h : LinkRegular U) (x : Site n) (i j : Fin 4) :
    PathC1 (fun z => clover (U z) x i j) p := by
  unfold clover
  exact (pathC1_const (1/8 : ℂ)).smul
    (pathC1_sum _ (fun _ _ => (h.pathTest _ _).sub (h.pathTest _ _).star))

theorem LinkRegular.curvature (h : LinkRegular U) (x : Site n) (i j : Fin 4) (a : Fin 3) :
    PathC1 (fun z => curvatureCoord (U z) x i j a) p :=
  (pathC1_const (-2:ℝ)).mul
    ((pathC1_const (physicalGenerator a)).mul (h.cloverTest x i j)).traceReal

theorem LinkRegular.spin (h : LinkRegular U) (x : Site n) (a : Fin 3) :
    PathC1 (fun z => curvatureSpin (U z) x a) p := by
  unfold curvatureSpin
  exact (pathC1_const (1/2:ℂ)).smul
    (pathC1_sum _ (fun i _ => pathC1_sum _ (fun j _ =>
      (h.curvature x i j a).complex.smul (pathC1_const _))))

theorem LinkRegular.currentTest (h : LinkRegular U) (x : Site n) (i α : Fin 4)
    (b : Slot n) : PathC1 (fun z => supercurrentRow (U z) x i α b) p := by
  unfold supercurrentRow
  exact pathC1_ite _ (((h.spin x _).mul (pathC1_const _)).entry _ _) (pathC1_const _)

theorem LinkRegular.traceTest (h : LinkRegular U) (x : Site n) (α : Fin 4)
    (b : Slot n) : PathC1 (fun z => curvatureTraceRow (U z) x α b) p := by
  unfold curvatureTraceRow
  exact pathC1_ite _ ((h.spin x _).entry _ _) (pathC1_const _)

theorem LinkRegular.equationTest (h : LinkRegular U) (hw : signBall (U p))
    (a m : ℝ) (f : Slot n → ℂ) (i : Slot n) :
    PathC1 (fun z => equationRow a m (U z) f i) p := by
  unfold equationRow
  have hm : PathC1 (fun z => massive (U z) m) p :=
    (pathC1_const ((m:ℂ) • (1 : Op n))).add
      ((pathC1_const ((1-m:ℝ):ℂ)).smul (h.dirac hw))
  exact (pathC1_const _).mul (pathC1_sum _ fun j _ =>
    (pathC1_const _).mul (hm.entry j i))

end XuGap

#print axioms XuGap.physical_axis_tangent
#print axioms XuGap.LinkRegular.edgeTest
#print axioms XuGap.LinkRegular.pathTest
#print axioms XuGap.LinkRegular.cloverTest
#print axioms XuGap.LinkRegular.curvature
#print axioms XuGap.LinkRegular.spin
#print axioms XuGap.LinkRegular.currentTest
#print axioms XuGap.LinkRegular.traceTest
#print axioms XuGap.LinkRegular.equationTest
