import Step05ActualNativeFineGaugeCovLeaf432
import Step05ActualNativeProductDerivativePrice432
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Group.Bounded

/-! Fixed actual physical compact stored-link factors: real chart
matrix exponentials, smooth on the full finite field space, unit
operator norm, and derivative bound on a fixed closed unit ball.
Every actual signed path occurrence will use one of these finite
physical factors, never an independent path polynomial. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff
variable {n:ℕ}[NeZero n]
local notation "V" => RawTopPhysicalPotential432 n

def rawTopNativeStoredLieLM432(e:Link n):V→ₗ[ℝ]Mat2 where
  toFun A:=rawTopPhysicalStoredMatrix432 A e
  map_add' A B:=by
    unfold rawTopPhysicalStoredMatrix432
    simp [Pi.add_apply,Complex.ofReal_add,add_smul,Finset.sum_add_distrib]
  map_smul' t A:=by
    unfold rawTopPhysicalStoredMatrix432
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro c _
    simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_smul]
    exact IsScalarTower.algebraMap_smul ℂ t ((A e c:ℂ) • colorBasis c)

def rawTopNativeStoredLieCLM432(e:Link n):V→L[ℝ]Mat2:=
  (rawTopNativeStoredLieLM432 e).toContinuousLinearMap

abbrev RawTopNativePhysicalDescriptor432(n:ℕ):=Link n×Bool

def rawTopNativePhysicalDescriptorFactor432(d:RawTopNativePhysicalDescriptor432 n)(A:V):Mat2:=
  if d.2 then fundamental (rawTopPhysicalRealFrame432 A 1 d.1)
  else fundamental ((rawTopPhysicalRealFrame432 A 1 d.1)⁻¹)

theorem rawTopNativePhysicalDescriptorNorm432(d:RawTopNativePhysicalDescriptor432 n)(A:V):
    ‖rawTopNativePhysicalDescriptorFactor432 d A‖=1:=by
  unfold rawTopNativePhysicalDescriptorFactor432
  by_cases h:d.2 <;> simp [h,fund_norm_one]

theorem rawTopNativePhysicalDescriptorSmooth432(d:RawTopNativePhysicalDescriptor432 n):
    ContDiff ℝ ⊤ (rawTopNativePhysicalDescriptorFactor432 d):=by
  by_cases h:d.2
  · have he:rawTopNativePhysicalDescriptorFactor432 d=
        NormedSpace.exp ∘ rawTopNativeStoredLieCLM432 d.1:=by
      funext A
      simp [rawTopNativePhysicalDescriptorFactor432,h,rawTopPhysicalRealFrameMatrix432,rawTopNativeStoredLieCLM432,rawTopNativeStoredLieLM432]
    rw [he]
    exact (contDiff_iff_contDiffAt.mpr (fun A=>(NormedSpace.exp_analytic (𝕂:=ℝ) A).contDiffAt)).comp
      (rawTopNativeStoredLieCLM432 d.1).contDiff
  · have he:rawTopNativePhysicalDescriptorFactor432 d=
        NormedSpace.exp ∘ fun A=>-rawTopNativeStoredLieCLM432 d.1 A:=by
      funext A
      simp [rawTopNativePhysicalDescriptorFactor432,h,rawTopPhysicalRealFrameInvMatrix432,rawTopNativeStoredLieCLM432,rawTopNativeStoredLieLM432]
    rw [he]
    exact (contDiff_iff_contDiffAt.mpr (fun A=>(NormedSpace.exp_analytic (𝕂:=ℝ) A).contDiffAt)).comp
      (rawTopNativeStoredLieCLM432 d.1).contDiff.neg

theorem rawTopNativePhysicalDescriptorDerivativeBound432:
    ∃D:ℝ,1≤D∧∀d:RawTopNativePhysicalDescriptor432 n,∀k:ℕ,k≤3→∀A:V,A∈Metric.closedBall (0:V) 1→
      ‖iteratedFDeriv ℝ k (rawTopNativePhysicalDescriptorFactor432 d) A‖≤D^k:=by
  classical
  have hC(d:RawTopNativePhysicalDescriptor432 n)(k:Fin 4):
      ∃C:ℝ,0≤C∧∀A:V,A∈Metric.closedBall (0:V) 1→
        ‖iteratedFDeriv ℝ k.val (rawTopNativePhysicalDescriptorFactor432 d) A‖≤C:=by
    obtain ⟨C,hC⟩:∃C:ℝ,∀A:V,A∈Metric.closedBall (0:V) 1→
      ‖iteratedFDeriv ℝ k.val (rawTopNativePhysicalDescriptorFactor432 d) A‖≤C:=
      (isCompact_closedBall (0:V) 1).exists_bound_of_continuousOn
        ((rawTopNativePhysicalDescriptorSmooth432 d).continuous_iteratedFDeriv (by simp)).continuousOn
    exact ⟨max C 0,le_max_right _ _,fun A hA=>(hC A hA).trans (le_max_left _ _)⟩
  choose C hC0 hCb using hC
  let D:ℝ:=1+∑d:RawTopNativePhysicalDescriptor432 n,∑k:Fin 4,C d k
  have hD:1≤D:=by
    unfold D
    have h:0≤∑d:RawTopNativePhysicalDescriptor432 n,∑k:Fin 4,C d k:=
      Finset.sum_nonneg (fun d _=>Finset.sum_nonneg (fun k _=>hC0 d k))
    linarith
  refine ⟨D,hD,?_⟩
  intro d k hk A hA
  by_cases hz:k=0
  · subst k; simp [norm_iteratedFDeriv_zero,rawTopNativePhysicalDescriptorNorm432]
  · let j:Fin 4:=⟨k,by omega⟩
    have h1:C d j≤∑j:Fin 4,C d j:=Finset.single_le_sum (f:=C d) (fun i _=>hC0 d i) (Finset.mem_univ j)
    have h2:(∑j:Fin 4,C d j)≤∑i:RawTopNativePhysicalDescriptor432 n,∑j:Fin 4,C i j:=
      Finset.single_le_sum (f:=fun i=>∑j:Fin 4,C i j) (fun i _=>Finset.sum_nonneg (fun j _=>hC0 i j)) (Finset.mem_univ d)
    have h3:C d j≤D:=by unfold D; linarith [h1.trans h2]
    exact (hCb d j A hA).trans (h3.trans (by
      calc D=D^1:=by simp
           _≤D^k:=pow_le_pow_right₀ hD (by omega)))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalDescriptorDerivativeBound432
