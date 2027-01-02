import ActualOldNativeLocalPathJetDeltaRebound432
import ActualOldNativePathJetFlatRebound432
/-! Local exact path-jet zero and first differences with the same fixed
stored reads. Convert L2 operator read price to each individual complex
entry for finite based/connector bank sup norms. -/
namespace XuGap.ActualNativePathJetPrice851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {n:ℕ}[NeZero n]

theorem actualOldL2EntryNormLe432(M:Mat2)(i j:Fin 2):‖M i j‖≤‖M‖:=by
  let v:EuclideanSpace ℂ (Fin 2):=EuclideanSpace.single j 1
  let w:EuclideanSpace ℂ (Fin 2):=(EuclideanSpace.equiv (Fin 2) ℂ).symm (M *ᵥ v)
  have hv:‖v‖=1:=by simp [v,EuclideanSpace.norm_single]
  have hw:‖w‖≤‖M‖:=by
    simpa [w,hv] using M.l2_opNorm_mulVec v
  have he:w i=M i j:=by
    change (M *ᵥ (fun k=>v k)) i=M i j
    have h:(fun k=>v k)=Pi.single j 1:=by funext k; simp [v,EuclideanSpace.single_apply,Pi.single_apply]
    rw [h,Matrix.mulVec_single_one]
    rfl
  rw [←he]
  exact (PiLp.norm_apply_le w i).trans hw

theorem actualOldLocalPathJetDeltaZero432(U V:Config n)(X:Link n→Mat2)(x:Site n)(p:List Step)(B ε:ℝ)
    (hB:0≤B)(hε:0≤ε)(hX:∀e,‖X e‖≤B)
    (h:∀e∈actualOldJetStoredReads432 x p,‖fundamental (U e)-fundamental (V e)‖≤ε ∧
      ‖fundamental ((U e)⁻¹)-fundamental ((V e)⁻¹)‖≤ε):
    ‖pathJet U X x p 0-pathJet V X x p 0‖≤(p.length:ℝ)*ε:=by
  classical
  let W:Config n:=fun e=>if e∈actualOldJetStoredReads432 x p then V e else U e
  have he: pathJet V X x p 0=pathJet W X x p 0:=actualOldPathJetReadEq432 V W X x p 0 (by
    intro e he; simp [W,he])
  rw [he]
  apply actualOldPathJetDeltaZero432 U W X x p B ε hB hε hX
  intro e
  by_cases he:e∈actualOldJetStoredReads432 x p
  · simpa [W,he] using h e he
  · simp [W,he,hε]

theorem actualOldLocalPathJetZeroEntryDelta432(U V:Config n)(X:Link n→Mat2)(x:Site n)(p:List Step)(B ε:ℝ)
    (hB:0≤B)(hε:0≤ε)(hX:∀e,‖X e‖≤B)
    (h:∀e∈actualOldJetStoredReads432 x p,‖fundamental (U e)-fundamental (V e)‖≤ε ∧
      ‖fundamental ((U e)⁻¹)-fundamental ((V e)⁻¹)‖≤ε)(i j:Fin 2):
    ‖pathJet U X x p 0 i j-pathJet V X x p 0 i j‖≤(p.length:ℝ)*ε:=
  (actualOldL2EntryNormLe432 (pathJet U X x p 0-pathJet V X x p 0) i j).trans
    (actualOldLocalPathJetDeltaZero432 U V X x p B ε hB hε hX h)

theorem actualOldLocalPathJetOneEntryDelta432(U V:Config n)(X:Link n→Mat2)(x:Site n)(p:List Step)(B ε:ℝ)
    (hB:0≤B)(hε:0≤ε)(hX:∀e,‖X e‖≤B)
    (h:∀e∈actualOldJetStoredReads432 x p,‖fundamental (U e)-fundamental (V e)‖≤ε ∧
      ‖fundamental ((U e)⁻¹)-fundamental ((V e)⁻¹)‖≤ε)(i j:Fin 2):
    ‖pathJet U X x p 1 i j-pathJet V X x p 1 i j‖≤(p.length:ℝ)^2*B*ε:=
  (actualOldL2EntryNormLe432 (pathJet U X x p 1-pathJet V X x p 1) i j).trans
    (actualOldLocalPathJetDeltaOne432 U V X x p B ε hB hε hX h)
end
end XuGap.ActualNativePathJetPrice851
#print axioms XuGap.ActualNativePathJetPrice851.actualOldLocalPathJetZeroEntryDelta432
#print axioms XuGap.ActualNativePathJetPrice851.actualOldLocalPathJetOneEntryDelta432
