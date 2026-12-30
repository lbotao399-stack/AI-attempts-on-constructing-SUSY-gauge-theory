import Regularity.RadialAction
import ColorColumn

/-!
# The lower-order term of the actual magnetic connection is continuous in position and fiber
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset


def potential (ε : ℝ) (i : Fin 4) (x : Vec) (w : Fiber) :=
  covariant ε (fun _ => w) i x

theorem color_add (v w : Fiber) (j : Fin 4) :
    colorField (v+w) j = colorField v j + colorField w j :=
  (colorEmbedding j).map_add v w

theorem color_zero (j : Fin 4) : colorField 0 j = 0 := (colorEmbedding j).map_zero

theorem covariant_split {u : Vec → Fiber} (p : Test u) (ε : ℝ) (i : Fin 4) (x : Vec) :
    covariant ε u i x = fderiv ℝ u x (e i) + potential ε i x (u x) := by
  apply color_ext
  intro j
  rw [covariant_matrix ε p.twice,color_add,potential,covariant_matrix ε contDiff_const]
  simp only [fderiv_const,Pi.zero_apply,ContinuousLinearMap.zero_apply,color_zero,zero_add]
  abel

theorem potential_smul (ε : ℝ) (i : Fin 4) (x : Vec) (r : ℝ) (v : Fiber) :
    potential ε i x (r • v) = r • potential ε i x v := by
  have d := parallel_derivative ε (v:=fun _ => r • v) contDiff_const i x
  have b := (parallel_derivative ε (v:=fun _ => v) contDiff_const i x).const_smul r
  have e : (fun t => parallel ε (fun _ => r • v) i (x,t)) =
      fun t => r • parallel ε (fun _ => v) i (x,t) := by
    funext t
    rw [parallel_actual,parallel_actual]
    exact ((fiberAct _).toContinuousLinearMap.restrictScalars ℝ).map_smul r v
  rw [e] at d
  exact d.unique b

theorem potential_cont (ε : ℝ) (i : Fin 4) :
    Continuous (fun p : Vec × Fiber => potential ε i p.1 p.2) := by
  let f (p : (Vec × Fiber) × ℝ) := rotate (matrixEdge ε i (p.1.1,p.2)) p.1.2
  have h : ContDiff ℝ ∞ f := rotate_smooth contDiff_fst.snd
    ((matrix_edge ε i).comp (contDiff_fst.fst.prodMk contDiff_snd))
  let g (z : Vec × Fiber) := fderiv ℝ f (z,0) (0,1)
  have b : Continuous g := ((contDiff_infty_iff_fderiv.mp h).2.continuous.comp
    (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have a (z : Vec × Fiber) : g z = potential ε i z.1 z.2 := by
    have t : HasDerivAt (fun s => f (z,s)) (g z) 0 :=
      ((contDiff_infty_iff_fderiv.mp h).1 (z,0)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0:ℝ) z).prodMk (hasDerivAt_id' 0))
    exact t.unique (parallel_derivative ε (v:=fun _ => z.2) contDiff_const i z.1)
  exact (funext a : g = fun z => potential ε i z.1 z.2) ▸ b

#print axioms XuGap.MagneticGrid.Regularity.potential
#print axioms XuGap.MagneticGrid.Regularity.color_add
#print axioms XuGap.MagneticGrid.Regularity.color_zero
#print axioms XuGap.MagneticGrid.Regularity.covariant_split
#print axioms XuGap.MagneticGrid.Regularity.potential_smul
#print axioms XuGap.MagneticGrid.Regularity.potential_cont

end XuGap.MagneticGrid.Regularity
