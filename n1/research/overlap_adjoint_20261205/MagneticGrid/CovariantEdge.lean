import FiberAction

/-!
# The covariant derivative on the actual adjoint spinor
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental colorBasis)
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.MagneticSpin947 (Spin)

def parallel (ε : ℝ) (v : Vec → Fiber) (i : Fin 4) (p : Vec × ℝ) : Fiber :=
  rotate (matrixEdge ε i p) (v (p.1+p.2 • e i))

theorem parallel_actual (ε : ℝ) (v : Vec → Fiber) (i : Fin 4) (x : Vec) (t : ℝ) :
    parallel ε v i (x,t) =
      fiberAct (special (edge ε t x i) (edge_SU _ _ _ _)) (v (x+t • e i)) :=
  rotate_actual _ _ _

theorem parallel_zero (ε : ℝ) (v : Vec → Fiber) (i : Fin 4) (x : Vec) :
    parallel ε v i (x,0) = v x := by
  have a : special (edge ε 0 x i) (edge_SU _ _ _ _) = (1:SU2) := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg Units.val (edge_zero ε x i)
  rw [parallel_actual,a,fiber_one,zero_smul,add_zero]

def insertSpins : (Fin 3 → Spin) →L[ℝ] Fiber :=
  (asSite.symm.toContinuousLinearMap).restrictScalars ℝ

theorem smooth_parallel {q : ℕ} (hq : q ≤ 2) (ε : ℝ) {v : Vec → Fiber}
    (h : ContDiff ℝ q v) (i : Fin 4) : ContDiff ℝ q (parallel ε v i) := by
  have e2 : ContDiff ℝ q (matrixEdge ε i) := (smooth_edge ε i).of_le (by exact_mod_cast hq)
  have st : ContDiff ℝ q (fun p => star (matrixEdge ε i p)) :=
    (starL' ℝ : Mat ≃L[ℝ] Mat).contDiff.comp e2
  have step : ContDiff ℝ q (fun p : Vec × ℝ => v (p.1+p.2 • e i)) :=
    h.comp (by fun_prop : ContDiff ℝ q (fun p : Vec × ℝ => p.1+p.2 • e i))
  let k (p : Vec × ℝ) (j : Fin 3) := ∑ l, (realCoeff j
    (matrixEdge ε i p * colorBasis l * star (matrixEdge ε i p)):ℂ) • v (p.1 + p.2 • e i) l
  have c : ContDiff ℝ q k := by
    apply contDiff_pi.mpr
    intro j
    apply ContDiff.sum
    intro l _
    have w : ContDiff ℝ q (fun p => matrixEdge ε i p * colorBasis l * star (matrixEdge ε i p)) :=
      (e2.mul contDiff_const).mul st
    have b : ContDiff ℝ q (fun p : Vec × ℝ => v (p.1+p.2 • e i) l) :=
      ((PiLp.proj (𝕜:=ℂ) 2 (fun _ : Fin 3 => Spin) l).restrictScalars ℝ).contDiff.comp step
    have d : ContDiff ℝ q (fun p => realCoeff j
        (matrixEdge ε i p * colorBasis l * star (matrixEdge ε i p))) :=
      (realCoeff j).contDiff.comp w
    simp only [Complex.coe_smul]
    exact d.smul b
  exact insertSpins.contDiff.comp c

def covariant (ε : ℝ) (v : Vec → Fiber) (i : Fin 4) (x : Vec) : Fiber :=
  fderiv ℝ (parallel ε v i) (x,0) (0,1)

theorem parallel_derivative (ε : ℝ) {v : Vec → Fiber} (h : ContDiff ℝ 2 v)
    (i : Fin 4) (x : Vec) :
    HasDerivAt (fun t => parallel ε v i (x,t)) (covariant ε v i x) 0 :=
  time_derivative _ (smooth_parallel (q:=2) le_rfl ε h i) x 0

theorem smooth_covariant (ε : ℝ) {v : Vec → Fiber} (h : ContDiff ℝ 2 v)
    (i : Fin 4) : ContDiff ℝ 1 (covariant ε v i) := by
  have c : ContDiff ℝ 2 (parallel ε v i) := smooth_parallel (q:=2) le_rfl ε h i
  have e : ContDiff ℝ 1 (fun p => fderiv ℝ (parallel ε v i) p (0,1)) :=
    (c.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
  exact e.comp (show ContDiff ℝ 1 (fun x : Vec => (x,(0:ℝ))) by fun_prop)

theorem velocity_skew (ε : ℝ) (x : Vec) (i : Fin 4) :
    star (velocity ε x i) = -velocity ε x i := by
  have a : HasDerivAt (fun t : ℝ => matrixEdge ε i (x,t)) (velocity ε x i) 0 := by
    simpa only [smul_zero,add_zero] using moving_edge ε x 0 i
  have b := a.star.mul a
  have eq : (fun t : ℝ => star (matrixEdge ε i (x,t))*matrixEdge ε i (x,t)) =
      fun _ => (1:Mat) := funext fun t => (edge_SU ε t x i).1
  rw [eq,matrixEdge_zero,star_one,one_mul,mul_one] at b
  exact eq_neg_of_add_eq_zero_left (b.unique (hasDerivAt_const _ _))

theorem covariant_matrix (ε : ℝ) {v : Vec → Fiber} (h : ContDiff ℝ 2 v)
    (i j : Fin 4) (x : Vec) :
    colorField (covariant ε v i x) j =
      colorField (fderiv ℝ v x (e i)) j + velocity ε x i * colorField (v x) j -
        colorField (v x) j * velocity ε x i := by
  have a : HasDerivAt (fun t : ℝ => matrixEdge ε i (x,t)) (velocity ε x i) 0 := by
    simpa only [smul_zero,add_zero] using moving_edge ε x 0 i
  have d : HasDerivAt (fun t : ℝ => v (x+t • e i)) (fderiv ℝ v x (e i)) 0 := by
    have k : HasDerivAt (fun t : ℝ => x + t • e i) (e i) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (e i)).const_add x
    simpa only [zero_smul,add_zero] using
      ((h.differentiable (by norm_num)) (x+(0:ℝ) • e i)).hasFDerivAt.comp_hasDerivAt 0 k
  have b := (a.mul ((colorEmbedding j).hasFDerivAt.comp_hasDerivAt 0 d)).mul a.star
  have l := (colorEmbedding j).hasFDerivAt.comp_hasDerivAt 0 (parallel_derivative ε h i x)
  have eq : (fun t : ℝ => colorEmbedding j (parallel ε v i (x,t))) =
      fun t => matrixEdge ε i (x,t)*colorEmbedding j (v (x+t • e i))*star (matrixEdge ε i (x,t)) := by
    funext t
    rw [parallel_actual]
    exact color_action _ _ _
  change HasDerivAt (fun t : ℝ => colorEmbedding j (parallel ε v i (x,t))) _ _ at l
  rw [eq] at l
  have q := l.unique b
  simp only [Function.comp_apply,matrixEdge_zero,zero_smul,add_zero,star_one,one_mul,mul_one,
    velocity_skew,mul_neg,←sub_eq_add_neg] at q
  rw [add_comm (colorField (fderiv ℝ v x (e i)) j)]
  exact q

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.parallel_actual
#print axioms XuGap.MagneticGrid.parallel_zero
#print axioms XuGap.MagneticGrid.smooth_parallel
#print axioms XuGap.MagneticGrid.parallel_derivative
#print axioms XuGap.MagneticGrid.smooth_covariant
#print axioms XuGap.MagneticGrid.velocity_skew
#print axioms XuGap.MagneticGrid.covariant_matrix
