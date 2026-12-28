import GridPatch

/-!
# The actual color action on one spinor at a lattice site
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

def fiberAct (g : SU2) : Fiber →ₗᵢ[ℂ] Fiber where
  toFun := linkRead g
  map_add' u v := by
    apply PiLp.ext
    intro j
    apply PiLp.ext
    intro i
    exact congrFun (mulVec_add (adMatrix g) (fun l => u l i) (fun l => v l i)) j
  map_smul' c u := by
    apply PiLp.ext
    intro j
    apply PiLp.ext
    intro i
    exact congrFun (mulVec_smul (adMatrix g) c (fun l => u l i)) j
  norm_map' := linkRead_isometric g

theorem fiber_one (u : Fiber) : fiberAct 1 u = u := by
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro i
  change (adMatrix 1 *ᵥ (fun l => u l i)) j = _
  rw [adjoint_one,one_mulVec]

theorem fiber_mul (g h : SU2) (v : Fiber) :
    fiberAct (g*h) v = fiberAct g (fiberAct h v) := by
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro i
  change (adMatrix (g*h) *ᵥ (fun l => v l i)) j = _
  rw [adjoint_mul,←mulVec_mulVec]
  rfl

theorem fiber_cancel (g : SU2) (v : Fiber) :
    fiberAct g (fiberAct g⁻¹ v) = v := by rw [←fiber_mul,mul_inv_cancel,fiber_one]

theorem fiber_injective (g : SU2) : Function.Injective (fiberAct g) :=
  (fiberAct g).injective

def colorField (v : Fiber) (i : Fin 4) : Mat :=
  ∑ j, v j i • colorBasis j

theorem color_action (g : SU2) (v : Fiber) (i : Fin 4) :
    colorField (fiberAct g v) i = fundamental g * colorField v i * star (fundamental g) := by
  change (∑ j, (adMatrix g *ᵥ (fun l => v l i)) j • colorBasis j) = _
  simp only [colorField,Matrix.mul_sum,Matrix.sum_mul,mul_smul_comm,smul_mul_assoc,adjoint_expand]
  simp only [mulVec,dotProduct,adMatrix,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

def colorEmbedding (i : Fin 4) : Fiber →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => colorField v i
      map_add' := by intro v w; simp [colorField,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro r v
        simp [colorField,Finset.smul_sum,←smul_smul] }

def realCoeff (i : Fin 3) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => colorCoeff A i
      map_add' := fun u v => colorCoeff_add _ _ _
      map_smul' := by
        intro r v
        rw [←Complex.coe_smul,colorCoeff_smul]
        rfl }

def rotate (A : Mat) (v : Fiber) : Fiber :=
  asSite.symm fun j => ∑ k, (realCoeff j (A * colorBasis k * star A):ℂ) • v k

theorem rotate_actual (u : U) (hu : SU u) (v : Fiber) :
    rotate u v = fiberAct (special u hu) v := by
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro i
  change (∑ k : Fin 3, (colorCoeff ((u:Mat) * colorBasis k * star (u:Mat)) j : ℂ) • v k :
    Spin) i = (adMatrix (special u hu) *ᵥ (fun k => v k i)) j
  simp only [Fin.sum_univ_three,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,mulVec,dotProduct,adMatrix,
    adjColor_eq_colorCoeff]
  rfl

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.fiber_one
#print axioms XuGap.MagneticGrid.fiber_mul
#print axioms XuGap.MagneticGrid.fiber_cancel
#print axioms XuGap.MagneticGrid.fiber_injective
#print axioms XuGap.MagneticGrid.color_action
#print axioms XuGap.MagneticGrid.rotate_actual
