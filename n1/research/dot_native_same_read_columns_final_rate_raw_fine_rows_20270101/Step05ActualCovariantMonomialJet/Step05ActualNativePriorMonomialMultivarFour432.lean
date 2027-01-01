import Step05ActualNativePhysicalCovDerivativeFour432
import Step05ActualNativeProductDerivativeColorFour432
import Step05ActualNativePriorExpSeriesRadial432

/-! Whole original numbered curvature monomial derivatives through4.
The real physical canonical paths are unchanged; polynomial price in
total actual route length holds on the actual fixed finite chart ball,
so a weighted original bank can supply its multivariate germ. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff
variable {n:ℕ}[NeZero n]
local notation "V" => RawTopPhysicalPotential432 n

theorem rawTopNativeActualPriorMonomialMultivarFour432(D:ℝ)(hD:1≤D)
    (hB:∀d:RawTopNativePhysicalDescriptor432 n,∀k:ℕ,k≤4→∀A:V,A∈Metric.closedBall (0:V) 1→
      ‖iteratedFDeriv ℝ k (rawTopNativePhysicalDescriptorFactor432 d) A‖≤D^k)
    (s:ℕ)(x:Site n)(route:Fin s→List Step)(f:Fin s→HistTwo)(c:Fin s→Fin 3)(P:ℕ)
    (hLen:∀i,(route i).length≤P):
    let C:=1+∑a:Fin 3,‖rawTopColorCoeffCLM432 a‖
    let F:=fun A:V=>∏i:Fin s,rawTopNativePhysicalCovLeaf432 x (route i) (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) (c i) A
    ContDiff ℝ 4 F∧∀k:ℕ,k≤4→∀A:V,A∈Metric.closedBall (0:V) 1→
      ‖iteratedFDeriv ℝ k F A‖≤C^s*((s:ℝ)*(((2*P+4:ℕ):ℝ)*D))^k:=by
  intro C F
  let G:=fun i:Fin s=>rawTopNativePhysicalCovLeaf432 x (route i) (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) (c i)
  let fs:=List.ofFn G
  have hf(i:Fin s):ContDiff ℝ 4 (G i):=
    (rawTopNativePhysicalCovLeafDerivativeFour432 D hD hB x (route i) _ _ _).1
  have hfs:∀g∈fs,ContDiff ℝ 4 g:=by
    intro g hg
    obtain ⟨i,rfl⟩:=(List.mem_ofFn' G g).mp hg
    exact hf i
  have he:F=rawTopNativeOrderedFunctionProduct432 fs:=by
    funext A
    unfold F rawTopNativeOrderedFunctionProduct432 fs
    rw [List.map_ofFn,List.prod_ofFn]
    rfl
  rw [he]
  refine ⟨rawTopNativeOrderedFunctionProductContDiffFour432 fs hfs,?_⟩
  intro k hk A hA
  have hC:0≤C:=by unfold C;positivity
  have hfsB:∀g∈fs,∀j:ℕ,j≤4→‖iteratedFDeriv ℝ j g A‖≤C*((((2*P+4:ℕ):ℝ)*D))^j:=by
    intro g hg j hj
    obtain ⟨i,rfl⟩:=(List.mem_ofFn' G g).mp hg
    have h1:‖rawTopColorCoeffCLM432 (c i)‖≤C:=by
      unfold C
      have hh:‖rawTopColorCoeffCLM432 (c i)‖≤∑a:Fin 3,‖rawTopColorCoeffCLM432 a‖:=
        Finset.single_le_sum (f:=fun a:Fin 3=>‖rawTopColorCoeffCLM432 a‖) (fun a _=>norm_nonneg (rawTopColorCoeffCLM432 a)) (Finset.mem_univ (c i))
      linarith
    have h2:(((2*(route i).length+4:ℕ):ℝ)*D)^j≤((((2*P+4:ℕ):ℝ)*D))^j:=by
      apply pow_le_pow_left₀ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact_mod_cast (show 2*(route i).length+4≤2*P+4 by have :=hLen i;omega)
    exact ((rawTopNativePhysicalCovLeafDerivativeFour432 D hD hB x (route i) _ _ _).2 j hj A hA).trans
      (mul_le_mul h1 h2 (by positivity) hC)
  have hh:=rawTopNativeOrderedProductDerivativeColorPriceFour432 fs A ((((2*P+4:ℕ):ℝ)*D)) C (by positivity) hC hfs hfsB k hk
  simpa [fs] using hh

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualPriorMonomialMultivarFour432
