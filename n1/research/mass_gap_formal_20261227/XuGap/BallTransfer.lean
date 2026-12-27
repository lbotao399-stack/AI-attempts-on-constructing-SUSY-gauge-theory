import XuGap.BallWaves

/-!
# Transfer through the first graded charge and the final output projection
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {A : Momentum → Y} {e : ℝ}

def TransferBand.through (T : TransferBand e A) (L : Y →L[ℂ] Y)
    (c : ∀ x y, T.shift x (L y) = L (T.shift x y)) :
    TransferBand e (fun x => L (A x)) where
  waves := ⟨T.waves.size,T.waves.freq,fun n j => L (T.waves.coeff n j)⟩
  size := T.size
  M := ‖L‖ * T.M
  bounded n x := by
    have h := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (T.bounded n x) (norm_nonneg _))
    simp only [FiniteWaves.eval,map_sum,map_smul] at h
    exact h
  limit x := by
    have h := (L.continuous.tendsto _).comp (T.limit x)
    simp only [Function.comp_def,FiniteWaves.eval,map_sum,map_smul] at h
    exact h
  shift := T.shift
  norm := T.norm
  cov x y := by rw [c,T.cov]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {Γ Q B : Module.End ℂ D} {G : Superalgebra D}
    {P : ℝ → H →L[ℂ] H} {z : ℂ} {r : EnergyCut (G.P 0) P} {he : 0 < e}
    [CompleteSpace H] {R : ℝ} {f : ContDiffBump (0 : ℝ)}
    (a : BallFamily G Γ f R)
    {U : Momentum → H →L[ℂ] H} {w : ℂ}

def BallFamily.realizes (r : EnergyCut (G.P 0) P) (he : 0 < e)
    (U : Momentum → H →L[ℂ] H) (w : ℂ) : Prop :=
  ∀ y v, (U (ballSpace y) + w • P e) v = P e (a.read y (r.core he.le v))

theorem BallFamily.first (hu : e ≤ 1) (hz : ‖z‖ ≤ 1) (h : a.realizes r he U w)
    (y : Spatial) (v : H) :
    bandAct (G.realCut r he.le z) false (U (ballSpace y)) v =
      descentPhase • P e (a.column r he hu hz y v) := by
  have l := G.real_first r he.le z (a.read y) _ (h y) v
  rw [map_add,map_smul,G.cut_constant r he z,smul_zero,add_zero] at l
  exact l

theorem BallFamily.project (hu : e ≤ 1) (hz : ‖z‖ ≤ 1)
    (h : a.realizes r he U w) (g : RegularBand U)
    {b : Fin 3 → ℝ} (hb : ∀ i, 0 < b i) :
    ‖spatialRead b (fun x => bandAct (G.realCut r he.le z) false (U x))‖ ≤
      ballConstant R f * √(b 0*b 1*b 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (fun v => ?_)
  have hi := (g.act (G.realCut r he.le z) false).spatial_int hb
  have hj := spatial_smear_integrable (boxKernel_integrable spatialKernel hb 0).1
    ((a.odd r he hu hz).contA v) (M := ballCost (timeBump f)*‖v‖) (fun y =>
      ((a.column r he hu hz y).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (a.column_cost r he hu hz y) (norm_nonneg _)))
  change Integrable (fun y => boxKernel spatialKernel b 0 y • a.column r he hu hz y v) at hj
  rw [spatialRead,ContinuousLinearMap.integral_apply hi]
  simp_rw [ContinuousLinearMap.smul_apply,a.first hu hz h,smul_comm _ descentPhase,
    ← (P e).map_smul (boxKernel spatialKernel b 0 _)]
  rw [integral_smul,(P e).integral_comp_comm hj,norm_smul,descentPhase_norm,one_mul]
  refine ((P e).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (r.contract _ he.le)).trans (a.box r he hu hz hb v))

#print axioms XuGap.BallFamily.first
#print axioms XuGap.BallFamily.project

end XuGap
