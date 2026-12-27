import XuGap.LiftDensity
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# One time for a family of energy units in the supremum norm
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

open BoundedContinuousFunction
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    {m : ℕ} {C : ℝ} (T : ι → LowerTransfer X m C)

def collectBand (f : ι → X) {R : ℝ} (h : ∀ i, ‖f i‖ ≤ R) : ι →ᵇ X :=
  .mkOfBound ⟨f,continuous_of_discreteTopology⟩ (2*R) (dist_le_two_norm' h)

def jointFlow (j : ℕ) : (ι →ᵇ X) →L[ℂ] (ι →ᵇ X) :=
  let u (x : ι →ᵇ X) (i : ι) := (T i).flow j (x i)
  have h (x : ι →ᵇ X) (i : ι) : ‖u x i‖ ≤ (1+(j:ℝ)) * ‖x‖ :=
    (((T i).flow j).le_opNorm _).trans (mul_le_mul ((T i).band j).norm
      (x.norm_coe_le_norm _) (norm_nonneg _) (by positivity))
  let F : (ι →ᵇ X) →ₗ[ℂ] (ι →ᵇ X) :=
    { toFun := fun x => collectBand _ (h x)
      map_add' := fun x y => BoundedContinuousFunction.ext fun i =>
        map_add ((T i).flow j) (x i) (y i)
      map_smul' := fun z x => BoundedContinuousFunction.ext fun i =>
        map_smul ((T i).flow j) z (x i) }
  F.mkContinuous (1+(j:ℝ)) fun x => (BoundedContinuousFunction.norm_le
    (by positivity)).mpr (h x)

omit [CompleteSpace X] in
theorem jointFlow_band (j : ℕ) : inTransferBand (jointFlow T j) j := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr
  intro i
  exact (((T i).flow j - (j * Complex.I) • (1 : X →L[ℂ] X)).le_opNorm (x i)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) ((T i).band j)).trans (x.norm_coe_le_norm i))

def jointStart (j : ℕ) : ι →ᵇ X :=
  collectBand (fun i => (T i).block j 0) (fun i => (T i).point j 0)

def jointBlock (j : ℕ) (t : ℝ) : ι →ᵇ X :=
  NormedSpace.exp ℂ ((t:ℂ) • jointFlow T j) (jointStart T j)

theorem jointBlock_deriv (j : ℕ) (t : ℝ) :
    HasDerivAt (jointBlock T j) (jointFlow T j (jointBlock T j t)) t := by
  have h := (hasDerivAt_exp_smul_const' (jointFlow T j) (t:ℂ)).clm_apply
    (hasDerivAt_const (t:ℂ) (jointStart T j))
  simpa only [jointBlock,Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_one,
    one_smul,ContinuousLinearMap.mul_apply,map_zero,add_zero] using
    h.scomp t Complex.ofRealCLM.hasDerivAt

theorem jointBlock_apply (j : ℕ) (t : ℝ) (i : ι) :
    jointBlock T j t i = (T i).block j t := by
  let V (s : ℝ) := jointBlock T j s i
  have h (s : ℝ) : HasDerivAt V ((T i).flow j (V s)) s :=
    ((evalCLM ℂ (β := X) i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _
      (jointBlock_deriv T j s)
  have e : V 0 = (T i).block j 0 := by
    unfold V jointBlock
    rw [Complex.ofReal_zero,zero_smul ℂ (jointFlow T j),NormedSpace.exp_zero,ContinuousLinearMap.one_apply]
    rfl
  have k := lift_exp_eq _ V h 0 t
  rw [e,lift_exp_eq _ _ ((T i).derivative j),zero_add] at k
  exact k.symm

#print axioms XuGap.jointFlow_band
#print axioms XuGap.jointBlock_deriv
#print axioms XuGap.jointBlock_apply

end XuGap
