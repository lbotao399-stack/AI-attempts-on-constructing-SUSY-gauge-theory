import Step05ActualNativeInsertedFactorUniformOrder432
import Step05ActualNativeProductDerivativeOrder432

/-! Exact original physical two-stage LEFT insertion exp(b) exp(a) U.
The inner b strike used by DQ acts on the already externally displaced
field. Every positive/inverse stored factor is its three true ordered
matrix factors, with constant unitary U and two independently read
fixed compact exponentials. No identification with exp(a+b). -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeAdjointPathLipschitz851
open scoped Matrix.Norms.L2Operator ContDiff Topology BigOperators
variable {n:ℕ}[NeZero n]
local notation "X"=>ActualFrameInput n
local notation "Y"=>X×X
local notation "C"=>Fin 3→ℝ

def rawTopNativeTwoStageInsertedField432(U:Config n)(p:Y):Config n:=
  actualOldPhysicalInsertedField432 (actualOldPhysicalInsertedField432 U p.1) p.2

def rawTopNativeTwoStageColorCLM432(e:Link n)(s:Bool):Y→L[ℝ]C:=
  if s then (rawTopNativeInsertedColorRead432 e).comp (ContinuousLinearMap.snd ℝ X X)
  else (rawTopNativeInsertedColorRead432 e).comp (ContinuousLinearMap.fst ℝ X X)

theorem rawTopNativeTwoStageColorNorm432(e:Link n)(s:Bool):‖rawTopNativeTwoStageColorCLM432 e s‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro p
  rw [one_mul]
  unfold rawTopNativeTwoStageColorCLM432
  split
  · change ‖rawTopNativeInsertedColorRead432 e p.2‖≤‖p‖
    exact ((rawTopNativeInsertedColorRead432 e).le_opNorm p.2).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (rawTopNativeInsertedColorReadNorm432 e)).trans (by change ‖p.2‖≤max ‖p.1‖ ‖p.2‖;exact le_max_right _ _))
  · change ‖rawTopNativeInsertedColorRead432 e p.1‖≤‖p‖
    exact ((rawTopNativeInsertedColorRead432 e).le_opNorm p.1).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (rawTopNativeInsertedColorReadNorm432 e)).trans (by change ‖p.1‖≤max ‖p.1‖ ‖p.2‖;exact le_max_left _ _))

def rawTopNativeTwoStageColorFactor432(e:Link n)(s t:Bool):Y→Mat2:=
  rawTopNativeFixedColorFactor432 s∘rawTopNativeTwoStageColorCLM432 e t

def rawTopNativeTwoStageFactorList432(U:Config n)(d:RawTopNativePhysicalDescriptor432 n):List (Y→Mat2):=
  if d.2 then [rawTopNativeTwoStageColorFactor432 d.1 true true,rawTopNativeTwoStageColorFactor432 d.1 true false,fun _=>fundamental (U d.1)]
  else [fun _=>fundamental ((U d.1)⁻¹),rawTopNativeTwoStageColorFactor432 d.1 false false,rawTopNativeTwoStageColorFactor432 d.1 false true]

theorem rawTopNativeTwoStageFactorListLength432(U:Config n)(d:RawTopNativePhysicalDescriptor432 n):
    (rawTopNativeTwoStageFactorList432 U d).length=3:=by unfold rawTopNativeTwoStageFactorList432;split <;>rfl

theorem rawTopNativeTwoStageFactorExact432(U:Config n)(d:RawTopNativePhysicalDescriptor432 n)(p:Y):
    rawTopNativeOrderedFunctionProduct432 (rawTopNativeTwoStageFactorList432 U d) p=
    (if d.2 then fundamental (rawTopNativeTwoStageInsertedField432 U p d.1)
      else fundamental ((rawTopNativeTwoStageInsertedField432 U p d.1)⁻¹)):=by
  rcases d with ⟨e,s⟩
  cases s
  · change fundamental ((U e)⁻¹)*
      (fundamental ((actualFrameExpGroup (fun c=>p.1 (e,c)))⁻¹)*
        (fundamental ((actualFrameExpGroup (fun c=>p.2 (e,c)))⁻¹)*1))=
      fundamental ((actualFrameExpGroup (fun c=>p.2 (e,c))*(actualFrameExpGroup (fun c=>p.1 (e,c))*U e))⁻¹)
    rw [mul_inv_rev,mul_inv_rev]
    simp [fund_mul,mul_assoc]
  · change fundamental (actualFrameExpGroup (fun c=>p.2 (e,c)))*
      (fundamental (actualFrameExpGroup (fun c=>p.1 (e,c)))*(fundamental (U e)*1))=
      fundamental (actualFrameExpGroup (fun c=>p.2 (e,c))*(actualFrameExpGroup (fun c=>p.1 (e,c))*U e))
    simp [fund_mul]

theorem rawTopNativeTwoStageColorSmooth432(e:Link n)(s t:Bool):ContDiff ℝ ⊤ (rawTopNativeTwoStageColorFactor432 e s t):=
  (rawTopNativeFixedColorFactorSmooth432 s).comp (rawTopNativeTwoStageColorCLM432 e t).contDiff

theorem rawTopNativeTwoStageColorUniformOrder432(K:ℕ):
    ∃D:ℝ,1≤D∧∀(n:ℕ)[NeZero n],∀(e:Link n)(s t:Bool)(p:ActualFrameInput n×ActualFrameInput n),
      ‖p‖≤1→∀ k : ℕ,k≤K→‖iteratedFDeriv ℝ k (rawTopNativeTwoStageColorFactor432 e s t) p‖≤D^k:=by
  obtain ⟨D,hD,hCap⟩:=rawTopNativeFixedColorCompactOrder432 K
  refine ⟨D,hD,?_⟩
  intro n _ e s t p hp k hk
  let P:=rawTopNativeTwoStageColorCLM432 e t
  have hP:‖P‖≤1:=rawTopNativeTwoStageColorNorm432 e t
  have hPp:‖P p‖≤1:=(P.le_opNorm p).trans ((mul_le_of_le_one_left (norm_nonneg _) hP).trans hp)
  unfold rawTopNativeTwoStageColorFactor432
  exact (rawTopNativeLocalLinearJetNormAt432 P hP _ p k ((rawTopNativeFixedColorFactorSmooth432 s).contDiffAt.of_le (by simp))).trans
    (hCap s k hk (P p) hPp)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageFactorExact432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoStageColorUniformOrder432
