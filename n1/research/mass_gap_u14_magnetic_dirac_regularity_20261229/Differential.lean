import Regularity.Joint

/-!
# Covariant metric compatibility and the exact Clifford current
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
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


variable {u v : Vec → Fiber}

theorem Test.metric (p : Test u) (q : Test v) (ε : ℝ) (i : Fin 4) (x : Vec) :
    fderiv ℝ (pairing u v) x (e i) =
      ⟪u x,covariant ε v i x⟫_ℂ + ⟪covariant ε u i x,v x⟫_ℂ := by
  have d := HasDerivAt.inner ℂ (parallel_derivative ε p.twice i x)
    (parallel_derivative ε q.twice i x)
  have a : ContDiff ℝ ∞ (pairing u v) := p.smooth.inner ℂ q.smooth
  have b := ((contDiff_infty_iff_fderiv.mp a).1
    (x+(0:ℝ) • e i)).hasFDerivAt.comp_hasDerivAt 0 (move x i)
  have s : (fun t => ⟪parallel ε u i (x,t),parallel ε v i (x,t)⟫_ℂ) =
      (pairing u v) ∘ (fun t => x+t • e i) := by
    funext t
    rw [parallel_actual,parallel_actual,(fiberAct _).inner_map_map]
    rfl
  rw [s,parallel_zero,parallel_zero] at d
  simpa only [zero_smul,add_zero] using b.unique d

theorem Test.parallel_spin (p : Test v) (ε : ℝ) (i j : Fin 4) (x : Vec) :
    covariant ε (fun y => G j (v y)) i x = G j (covariant ε v i x) := by
  let L := (G j).toContinuousLinearMap.restrictScalars ℝ
  have d := L.hasFDerivAt.comp_hasDerivAt 0 (parallel_derivative ε p.twice i x)
  have q := parallel_derivative ε (p.cliff j).twice i x
  rw [show (fun t => parallel ε (fun y => G j (v y)) i (x,t)) =
      L ∘ (fun t => parallel ε v i (x,t)) from ?_] at q
  · exact q.unique d
  funext t
  change _ = G j (parallel _ _ _ _)
  rw [parallel_actual,parallel_actual,commutes]

def current (u v : Vec → Fiber) (i : Fin 4) := pairing u (fun x => G i (v x))

theorem smooth_current (p : Test u) (q : Test v) (i : Fin 4) :
    ContDiff ℝ ∞ (current u v i) := p.smooth.inner ℂ (q.cliff i).smooth

theorem current_period (p : Test u) (q : Test v) (i : Fin 4) (x : Vec) (j : Fin 4) :
    current u v i (x+e j) = current u v i x := by
  simp only [current,pairing,p.seam x j,q.seam x j,commutes,LinearIsometry.inner_map_map]

theorem Test.divergence (p : Test u) (q : Test v) (ε : ℝ) (x : Vec) :
    ∑ i, fderiv ℝ (current u v i) x (e i) = pairing u (D ε v) x + pairing (D ε u) v x := by
  have a (i : Fin 4) : fderiv ℝ (current u v i) x (e i) =
      ⟪u x,G i (covariant ε v i x)⟫_ℂ + ⟪G i (covariant ε u i x),v x⟫_ℂ := by
    rw [current,p.metric (q.cliff i) ε,q.parallel_spin,symmetric]
  simp only [a,Finset.sum_add_distrib,pairing,D,inner_sum,sum_inner]

#print axioms XuGap.MagneticGrid.Regularity.Test.metric
#print axioms XuGap.MagneticGrid.Regularity.Test.parallel_spin
#print axioms XuGap.MagneticGrid.Regularity.current
#print axioms XuGap.MagneticGrid.Regularity.smooth_current
#print axioms XuGap.MagneticGrid.Regularity.current_period
#print axioms XuGap.MagneticGrid.Regularity.Test.divergence

end XuGap.MagneticGrid.Regularity
