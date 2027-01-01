import Step05ActualNativeLocalOccurrencePullback432
import Step05ActualNativePhysicalPathDerivative432

/-! Original stored-link factor jets have a period-independent upper
bound: only the fixed three real color coordinates enter each oriented
SU(2) group factor. The full physical finite field size is not charged. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
local notation "C" => Fin 3→ℝ
def rawTopNativeFixedColorFactor432(s:Bool)(v:C):Mat2:=
  if s then fundamental (actualFrameExpGroup v) else fundamental ((actualFrameExpGroup v)⁻¹)

theorem rawTopNativeFixedColorFactorSmooth432(s:Bool):
    ContDiff ℝ ⊤ (rawTopNativeFixedColorFactor432 s):=by
  let e:Link 1:=((0,0,0,0),0)
  let U:C→L[ℝ](RawTopPhysicalPotential432 1):=LinearMap.toContinuousLinearMap {
    toFun := fun v _=>v
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }
  have he:rawTopNativeFixedColorFactor432 s=rawTopNativePhysicalDescriptorFactor432 (e,s)∘U:=by
    funext v
    unfold rawTopNativeFixedColorFactor432 rawTopNativePhysicalDescriptorFactor432 rawTopPhysicalRealFrame432
    change _=if s then fundamental (actualFrameExpGroup (fun a=>1*v a)) else fundamental ((actualFrameExpGroup (fun a=>1*v a))⁻¹)
    simp only [one_mul]
  rw [he]
  exact (rawTopNativePhysicalDescriptorSmooth432 (e,s)).comp U.contDiff

variable {n:ℕ}[NeZero n]
local notation "V" => RawTopPhysicalPotential432 n

def rawTopNativePhysicalColorReadCLM432(e:Link n):V→L[ℝ]C:=
  LinearMap.toContinuousLinearMap {
    toFun := fun A=>A e
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }

theorem rawTopNativePhysicalColorReadNorm432(e:Link n):
    ‖rawTopNativePhysicalColorReadCLM432 e‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro A
  rw [one_mul]
  exact norm_le_pi_norm A e

theorem rawTopNativePhysicalColorFactorExact432(d:RawTopNativePhysicalDescriptor432 n):
    rawTopNativePhysicalDescriptorFactor432 d=
      rawTopNativeFixedColorFactor432 d.2∘rawTopNativePhysicalColorReadCLM432 d.1:=by
  funext A
  unfold rawTopNativePhysicalDescriptorFactor432 rawTopNativeFixedColorFactor432 rawTopPhysicalRealFrame432
  have h:(fun a:Fin 3=>(1:ℝ)*A d.1 a)=(rawTopNativePhysicalColorReadCLM432 d.1) A:=by
    funext a
    change (1:ℝ)*A d.1 a=A d.1 a
    ring
  rw [h]
  rfl

theorem rawTopNativePhysicalDescriptorUniformJet432:
    ∃D:ℝ,1≤D∧∀(n:ℕ)[NeZero n],∀d:RawTopNativePhysicalDescriptor432 n,∀k:ℕ,k≤4→
      ‖iteratedFDeriv ℝ k (rawTopNativePhysicalDescriptorFactor432 d) 0‖≤D^k:=by
  classical
  let D:=1+∑s:Bool,∑k:Fin 5,‖iteratedFDeriv ℝ k.val (rawTopNativeFixedColorFactor432 s) 0‖
  have hD:1≤D:=by
    unfold D
    have hh:0≤∑s:Bool,∑k:Fin 5,‖iteratedFDeriv ℝ k.val (rawTopNativeFixedColorFactor432 s) 0‖:=by positivity
    linarith
  refine ⟨D,hD,?_⟩
  intro n hn d k hk
  by_cases h:k=0
  · subst k
    simp [norm_iteratedFDeriv_zero,rawTopNativePhysicalDescriptorNorm432]
  let j:Fin 5:=⟨k,by omega⟩
  rw [rawTopNativePhysicalColorFactorExact432]
  refine (rawTopNativeLocalLinearJetNorm432 _ (rawTopNativePhysicalColorReadNorm432 d.1) _ k
    ((rawTopNativeFixedColorFactorSmooth432 d.2).of_le (by simp)).contDiffAt).trans ?_
  have h1:‖iteratedFDeriv ℝ j.val (rawTopNativeFixedColorFactor432 d.2) 0‖≤
      ∑i:Fin 5,‖iteratedFDeriv ℝ i.val (rawTopNativeFixedColorFactor432 d.2) 0‖:=
    Finset.single_le_sum (f:=fun i:Fin 5=>‖iteratedFDeriv ℝ i.val (rawTopNativeFixedColorFactor432 d.2) 0‖) (fun i _=>norm_nonneg _) (Finset.mem_univ j)
  have h2:(∑i:Fin 5,‖iteratedFDeriv ℝ i.val (rawTopNativeFixedColorFactor432 d.2) 0‖)≤
      ∑s:Bool,∑i:Fin 5,‖iteratedFDeriv ℝ i.val (rawTopNativeFixedColorFactor432 s) 0‖:=
    Finset.single_le_sum (f:=fun s:Bool=>∑i:Fin 5,‖iteratedFDeriv ℝ i.val (rawTopNativeFixedColorFactor432 s) 0‖) (fun s _=>Finset.sum_nonneg (fun i _=>norm_nonneg _)) (Finset.mem_univ d.2)
  have h3:‖iteratedFDeriv ℝ k (rawTopNativeFixedColorFactor432 d.2) 0‖≤D:=by
    unfold D
    linarith [h1.trans h2]
  exact h3.trans (by
    calc D=D^1:=by simp
         _≤D^k:=pow_le_pow_right₀ hD (by omega))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalColorFactorExact432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalDescriptorUniformJet432
