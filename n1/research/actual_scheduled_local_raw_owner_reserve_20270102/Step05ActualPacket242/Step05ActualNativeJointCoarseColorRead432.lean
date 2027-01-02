import Step05ActualNativeRawJointNoiseMultivariate432
import Step05ActualNativeSignedMatrixJetPullback432

/-! Literal coarse-frame and coarse-strike reads of the same full
original physical joint input. Each is a contraction onto the fixed
three-color chart, so actual signed group factors keep their true
before-period derivative price. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeAdditiveAxialCurl851
open scoped Matrix.Norms.L2Operator ContDiff Topology BigOperators
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "X"=>RawTopActualJointAllInput432 N M
local notation "C"=>Fin 3→ℝ

def rawTopNativeJointFineInputCLM432:X→L[ℝ]ActualFrameInput N.val:=
  ContinuousLinearMap.fst ℝ _ _

theorem rawTopNativeJointFineInputNorm432:‖rawTopNativeJointFineInputCLM432 N M‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro p
  rw [one_mul]
  exact norm_fst_le p

def rawTopNativeJointFrameColorCLM432(y:Site M.val):X→L[ℝ]C:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun p c=>p.2.1 (y,c)
    map_add':=by intros;rfl
    map_smul':=by intros;rfl }

def rawTopNativeJointStrikeColorCLM432(e:Link M.val):X→L[ℝ]C:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun p c=>p.2.2 (e,c)
    map_add':=by intros;rfl
    map_smul':=by intros;rfl }

theorem rawTopNativeJointFrameColorNorm432(y:Site M.val):‖rawTopNativeJointFrameColorCLM432 N M y‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro p
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro c
  exact (norm_le_pi_norm p.2.1 (y,c)).trans ((norm_fst_le p.2).trans (norm_snd_le p))

theorem rawTopNativeJointStrikeColorNorm432(e:Link M.val):‖rawTopNativeJointStrikeColorCLM432 N M e‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro p
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro c
  exact (norm_le_pi_norm p.2.2 (e,c)).trans ((norm_snd_le p.2).trans (norm_snd_le p))

theorem rawTopNativeJointFrameColorJet432(y:Site M.val)(s:Bool):
    let f:=fun p:X=>if s then fundamental (actualFrameExpGroup (fun c=>p.2.1 (y,c))) else
      fundamental ((actualFrameExpGroup (fun c=>p.2.1 (y,c)))⁻¹)
    f 0=1∧ContDiffAt ℝ ⊤ f 0∧∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k f 0‖≤rawTopNativeFixedColorJetConst432^k:=by
  intro f
  have he:f=rawTopNativeFixedColorFactor432 s∘rawTopNativeJointFrameColorCLM432 N M y:=rfl
  rw [he]
  refine ⟨by rw [Function.comp_apply,map_zero];cases s <;> simp [rawTopNativeFixedColorFactor432,actualOldFrameExpZero432,fund_one],
    ((rawTopNativeFixedColorFactorSmooth432 s).comp (rawTopNativeJointFrameColorCLM432 N M y).contDiff).contDiffAt,?_⟩
  intro k hk hk4
  exact rawTopNativeFixedColorJetPullback432 _ (rawTopNativeJointFrameColorNorm432 N M y) s k hk hk4

theorem rawTopNativeJointStrikeColorJet432(e:Link M.val)(s:Bool):
    let f:=fun p:X=>if s then fundamental (actualFrameExpGroup (fun c=>p.2.2 (e,c))) else
      fundamental ((actualFrameExpGroup (fun c=>p.2.2 (e,c)))⁻¹)
    f 0=1∧ContDiffAt ℝ ⊤ f 0∧∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k f 0‖≤rawTopNativeFixedColorJetConst432^k:=by
  intro f
  have he:f=rawTopNativeFixedColorFactor432 s∘rawTopNativeJointStrikeColorCLM432 N M e:=rfl
  rw [he]
  refine ⟨by rw [Function.comp_apply,map_zero];cases s <;> simp [rawTopNativeFixedColorFactor432,actualOldFrameExpZero432,fund_one],
    ((rawTopNativeFixedColorFactorSmooth432 s).comp (rawTopNativeJointStrikeColorCLM432 N M e).contDiff).contDiffAt,?_⟩
  intro k hk hk4
  exact rawTopNativeFixedColorJetPullback432 _ (rawTopNativeJointStrikeColorNorm432 N M e) s k hk hk4

theorem rawTopNativeJointFineGroupJet432(u:ActualFrameInput N.val→SU2)(s:Bool)(D:ℝ)(hD:1≤D)
    (h0:fundamental (u 0)=1)(hs:ContDiffAt ℝ ⊤ (fun a=>fundamental (u a)) 0)
    (hJet:∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k (fun a=>fundamental (u a)) 0‖≤D^k):
    let f:=fun p:X=>if s then fundamental (u p.1) else fundamental ((u p.1)⁻¹)
    f 0=1∧ContDiffAt ℝ ⊤ f 0∧∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k f 0‖≤D^k:=by
  intro f
  let P:=rawTopNativeJointFineInputCLM432 N M
  let g:=fun a:ActualFrameInput N.val=>fundamental (u a)
  have hS:ContDiffAt ℝ ⊤ (g∘P) 0:=by
    have hh:=hs
    rw [←map_zero P] at hh
    exact hh.comp 0 P.contDiff.contDiffAt
  have he:f=(if s then g∘P else rawTopNativeMat2StarCLM432∘g∘P):=by
    cases s
    · funext p;change fundamental ((u p.1)⁻¹)=star (fundamental (u p.1));rw [fund_inv]
    · rfl
  rw [he]
  refine ⟨?_,?_,?_⟩
  · cases s <;> simp [g,P,h0,rawTopNativeMat2StarCLM432]
  · cases s
    · exact rawTopNativeMat2StarCLM432.contDiff.contDiffAt.comp _ hS
    · exact hS
  · intro k hk hk4
    exact (rawTopNativeMat2StarJetPullback432 P (rawTopNativeJointFineInputNorm432 N M) g s k (hs.of_le (by simp))).trans (hJet k hk hk4)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointFineInputNorm432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointFrameColorJet432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointStrikeColorJet432

#print axioms Step17Source.Occupied.Marked.rawTopNativeJointFineGroupJet432
