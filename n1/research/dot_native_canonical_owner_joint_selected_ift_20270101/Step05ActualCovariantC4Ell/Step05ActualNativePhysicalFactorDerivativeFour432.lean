import Step05ActualNativePhysicalFactorDerivative432

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff
variable {n:ℕ}[NeZero n]
local notation "V" => RawTopPhysicalPotential432 n

theorem rawTopNativePhysicalDescriptorDerivativeBoundFour432:
    ∃D:ℝ,1≤D∧∀d:RawTopNativePhysicalDescriptor432 n,∀k:ℕ,k≤4→∀A:V,A∈Metric.closedBall (0:V) 1→
      ‖iteratedFDeriv ℝ k (rawTopNativePhysicalDescriptorFactor432 d) A‖≤D^k:=by
  classical
  have hC(d:RawTopNativePhysicalDescriptor432 n)(k:Fin 5):
      ∃C:ℝ,0≤C∧∀A:V,A∈Metric.closedBall (0:V) 1→
        ‖iteratedFDeriv ℝ k.val (rawTopNativePhysicalDescriptorFactor432 d) A‖≤C:=by
    obtain ⟨C,hC⟩:∃C:ℝ,∀A:V,A∈Metric.closedBall (0:V) 1→
      ‖iteratedFDeriv ℝ k.val (rawTopNativePhysicalDescriptorFactor432 d) A‖≤C:=
      (isCompact_closedBall (0:V) 1).exists_bound_of_continuousOn
        ((rawTopNativePhysicalDescriptorSmooth432 d).continuous_iteratedFDeriv (by simp)).continuousOn
    exact ⟨max C 0,le_max_right _ _,fun A hA=>(hC A hA).trans (le_max_left _ _)⟩
  choose C hC0 hCb using hC
  let D:ℝ:=1+∑d:RawTopNativePhysicalDescriptor432 n,∑k:Fin 5,C d k
  have hD:1≤D:=by
    unfold D
    have h:0≤∑d:RawTopNativePhysicalDescriptor432 n,∑k:Fin 5,C d k:=
      Finset.sum_nonneg (fun d _=>Finset.sum_nonneg (fun k _=>hC0 d k))
    linarith
  refine ⟨D,hD,?_⟩
  intro d k hk A hA
  by_cases hz:k=0
  · subst k; simp [norm_iteratedFDeriv_zero,rawTopNativePhysicalDescriptorNorm432]
  · let j:Fin 5:=⟨k,by omega⟩
    have h1:C d j≤∑j:Fin 5,C d j:=Finset.single_le_sum (f:=C d) (fun i _=>hC0 d i) (Finset.mem_univ j)
    have h2:(∑j:Fin 5,C d j)≤∑i:RawTopNativePhysicalDescriptor432 n,∑j:Fin 5,C i j:=
      Finset.single_le_sum (f:=fun i=>∑j:Fin 5,C i j) (fun i _=>Finset.sum_nonneg (fun j _=>hC0 i j)) (Finset.mem_univ d)
    have h3:C d j≤D:=by unfold D; linarith [h1.trans h2]
    exact (hCb d j A hA).trans (h3.trans (by
      calc D=D^1:=by simp
           _≤D^k:=pow_le_pow_right₀ hD (by omega)))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalDescriptorDerivativeBoundFour432
