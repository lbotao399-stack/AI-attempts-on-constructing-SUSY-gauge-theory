import Step05ActualNativeWeakRootedModelCompactOrder432
import Step05ActualNativeMat2StarCLM432

/-! Genuine weak two-stage connector matrix model: exact two selected
rooted frame models, original ordered middle physical path, and
right inverse via matrix adjoint. Fixed before-period derivative
price through all finite K, local two endpoint weak banks only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix.Norms.L2Operator BigOperators ContDiff Topology
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I
variable {n:ℕ}[NeZero n]
local notation "X"=>ActualFrameInput n
local notation "Y"=>X×X

def rawTopNativeWeakConnectorModel432(ψ:F→Z)(U:Config n)(rL rR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)
    (i0 i j:I)(x:Site n)(p:List Step)(a:Y):Mat2:=
  rawTopNativeWeakRootedModel432 ψ U rL lift σL i0 i a*
    rawTopNativeTwoStageWordMatrix432 U (rawTopNativePathDescriptors432 x p) a*
    star (rawTopNativeWeakRootedModel432 ψ U rR lift σR i0 j a)

theorem rawTopNativeWeakConnectorModelCompactOrder432(ψ:F→Z)(h0:ψ actualOldBasedFlatBank432=0)
    (hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)(K:ℕ):
    ∃r B:ℝ,0<r∧1≤B∧∀(n:ℕ)[NeZero n],∀(U:Config n)(rL rR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)(P:ℕ),
      (∀i j,|lift i j|≤(P:ℤ))→∀i0 i j:I,∀(x:Site n)(p:List Step),∀a:ActualFrameInput n×ActualFrameInput n,‖a‖≤1→
      ‖rawTopNativeTwoStageActualBasedBank432 U rL lift σL a-actualOldBasedFlatBank432‖≤r→
      ‖rawTopNativeTwoStageActualBasedBank432 U rR lift σR a-actualOldBasedFlatBank432‖≤r→
      ContDiffAt ℝ K (rawTopNativeWeakConnectorModel432 ψ U rL rR lift σL σR i0 i j x p) a∧
      ∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k (rawTopNativeWeakConnectorModel432 ψ U rL rR lift σL σR i0 i j x p) a‖≤
        (B*(1+P+p.length:ℝ))^k:=by
  obtain ⟨r,BR,hr,hBR,hRoot⟩:=rawTopNativeWeakRootedModelCompactOrder432 ψ h0 hψ K
  obtain ⟨BW,hBW,hWord⟩:=rawTopNativeTwoStageWordUniformOrder432 K
  let B0:=BR+3*BW
  have hB0:1≤B0:=by unfold B0;nlinarith
  refine ⟨r,3*B0,hr,by linarith,?_⟩
  intro n _ U rL rR lift σL σR P hLift i0 i j x p a ha hcloseL hcloseR
  let FL:=rawTopNativeWeakRootedModel432 ψ U rL lift σL i0 i
  let FR:=rawTopNativeWeakRootedModel432 ψ U rR lift σR i0 j
  let G:=rawTopNativeMat2StarCLM432∘FR
  let ds:=rawTopNativePathDescriptors432 x p
  let W:=rawTopNativeTwoStageWordMatrix432 U ds
  let D:=B0*(1+P+p.length:ℝ)
  have hD:1≤D:=by unfold D;nlinarith
  have hRL:=hRoot n U rL lift σL P hLift i0 i a ha hcloseL
  have hRR:=hRoot n U rR lift σR P hLift i0 j a ha hcloseR
  have hRD:BR*(1+P:ℝ)≤D:=by unfold D B0;nlinarith
  have hWD:((3*ds.length:ℕ):ℝ)*BW≤D:=by
    have hh:ds.length=p.length:=rawTopNativePathDescriptorLength432 x p
    rw [hh]
    push_cast
    unfold D B0
    nlinarith
  have hG:ContDiffAt ℝ K G a:=rawTopNativeMat2StarCLM432.contDiff.contDiffAt.comp _ hRR.1
  let fs:List ((ActualFrameInput n×ActualFrameInput n)→Mat2):=[FL,W,G]
  have hfs:∀f∈fs,ContDiffAt ℝ K f a:=by
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact hRL.1
    · exact (rawTopNativeTwoStageWordSmooth432 U ds).contDiffAt.of_le (by simp)
    · exact hG
  have hJet:∀f∈fs,∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k f a‖≤D^k:=by
    intro f hf k hk
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact (hRL.2 k hk).trans (pow_le_pow_left₀ (by positivity) hRD _)
    · exact (hWord n U ds a ha k hk).trans (by rw [←mul_pow];exact pow_le_pow_left₀ (by positivity) hWD _)
    · refine (rawTopNativeMat2StarCLM432.norm_iteratedFDeriv_comp_left hRR.1 (x:=a) (n:=k) (by exact_mod_cast hk)).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) rawTopNativeMat2StarNorm432).trans
        ((hRR.2 k hk).trans (pow_le_pow_left₀ (by positivity) hRD _))
  have he:rawTopNativeWeakConnectorModel432 ψ U rL rR lift σL σR i0 i j x p=rawTopNativeOrderedFunctionProduct432 fs:=by
    funext a
    unfold rawTopNativeWeakConnectorModel432 fs
    simp [FL,FR,G,W,ds,rawTopNativeOrderedFunctionProduct432,rawTopNativeMat2StarCLM432,mul_assoc]
  rw [he]
  refine ⟨rawTopNativeOrderedFunctionProductContDiffAtOrder432 K fs a hfs,?_⟩
  intro k hk
  have h:=rawTopNativeOrderedLocalProductDerivativePriceOrder432 K fs a D (by linarith) hfs hJet k hk
  exact h.trans_eq (by unfold fs D;simp;ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeWeakConnectorModelCompactOrder432
