import Regularity.LowerOrder

/-!
# Joint estimates in deformation, base and vector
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

open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)


theorem flexible_charge (i : Fin 4) :
    ContDiff ℝ ∞ (fun p : (ℝ × Vec) × ℝ => chargeEntry p.1.1 p.2 p.1.2 i) := by
  have h : ContDiff ℝ ∞ (fun p : (ℝ × Vec) × ℝ => p.2*p.1.1*e i 0/2) :=
    ((contDiff_snd.mul contDiff_fst.fst).mul contDiff_const).div_const _
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)).mul
    (phi_smooth.comp (reflection_smooth.comp contDiff_fst.snd))

def mixedEdge (i : Fin 4) (p : (ℝ × Vec) × ℝ) := matrixEdge p.1.1 i (p.1.2,p.2)

theorem flexible_edge (i : Fin 4) : ContDiff ℝ ∞ (mixedEdge i) := by
  have h : ContDiff ℝ ∞ (fun p : (ℝ × Vec) × ℝ => p.2*edgeAngle p.1.2 i) := by
    unfold edgeAngle
    fun_prop
  exact (cayley_smooth.comp (flexible_charge i)).mul (rotation_smooth.comp h)

theorem flexible_potential (i : Fin 4) :
    Continuous (fun p : (ℝ × Vec) × Fiber => potential p.1.1 i p.1.2 p.2) := by
  let f (p : ((ℝ × Vec) × Fiber) × ℝ) :=
    rotate (mixedEdge i (p.1.1,p.2)) p.1.2
  have j : ContDiff ℝ ∞ (fun p : ((ℝ × Vec) × Fiber) × ℝ => (p.1.1,p.2)) :=
    contDiff_fst.fst.prodMk contDiff_snd
  have h : ContDiff ℝ ∞ f := rotate_smooth contDiff_fst.snd ((flexible_edge i).comp j)
  let g (z : (ℝ × Vec) × Fiber) := fderiv ℝ f (z,0) (0,1)
  have b : Continuous g := ((contDiff_infty_iff_fderiv.mp h).2.continuous.comp
    (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have a (z : (ℝ × Vec) × Fiber) : g z = potential z.1.1 i z.1.2 z.2 := by
    have t : HasDerivAt (fun s => f (z,s)) (g z) 0 :=
      ((contDiff_infty_iff_fderiv.mp h).1 (z,0)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0:ℝ) z).prodMk (hasDerivAt_id' 0))
    exact t.unique (parallel_derivative z.1.1 (v:=fun _ => z.2) contDiff_const i z.1.2)
  exact (funext a : g = fun z => potential z.1.1 i z.1.2 z.2) ▸ b

def correction (z : ℝ × Vec) (v : Fiber) :=
  ∑ i, G i (potential z.1 i z.2 v)

theorem correction_smul (z : ℝ × Vec) (r : ℝ) (v : Fiber) :
    correction z (r • v) = r • correction z v := by
  simp only [correction,potential_smul,spin_smul,smul_sum]

theorem correction_cont : Continuous (fun p : (ℝ × Vec) × Fiber => correction p.1 p.2) :=
  continuous_finset_sum _ fun i _ => (gammaReal i).continuous.comp (flexible_potential i)

#print axioms XuGap.MagneticGrid.Regularity.flexible_charge
#print axioms XuGap.MagneticGrid.Regularity.mixedEdge
#print axioms XuGap.MagneticGrid.Regularity.flexible_edge
#print axioms XuGap.MagneticGrid.Regularity.flexible_potential
#print axioms XuGap.MagneticGrid.Regularity.correction
#print axioms XuGap.MagneticGrid.Regularity.correction_smul
#print axioms XuGap.MagneticGrid.Regularity.correction_cont

end XuGap.MagneticGrid.Regularity
