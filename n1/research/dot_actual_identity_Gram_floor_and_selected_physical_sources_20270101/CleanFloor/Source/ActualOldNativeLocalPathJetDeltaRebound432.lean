import ActualOldNativePathJetDeltaOneRebound432

namespace XuGap.ActualNativePathJetPrice851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldJetStoredRead432(x:Site n)(s:Step):Link n:=
  match s with
  | .inl j=>(x,j)
  | .inr j=>(retreat x j,j)

def actualOldJetStoredReads432(x:Site n)(p:List Step):List (Link n):=
  match p with
  | []=>[]
  | s::q=>actualOldJetStoredRead432 x s::actualOldJetStoredReads432 (stepEnd x s) q

theorem actualOldStepJetReadEq432(U V:Config n)(X:Link n→Mat2)(x:Site n)(s:Step)(k:ℕ)
    (h:U (actualOldJetStoredRead432 x s)=V (actualOldJetStoredRead432 x s)):
    stepJet U X x s k=stepJet V X x s k:=by
  cases s <;> simp [actualOldJetStoredRead432] at h <;> simp [stepJet,h]

theorem actualOldPathJetReadEq432(U V:Config n)(X:Link n→Mat2)(x:Site n)(p:List Step)(k:ℕ)
    (h:∀e∈actualOldJetStoredReads432 x p,U e=V e):
    pathJet U X x p k=pathJet V X x p k:=by
  induction p generalizing x k with
  | nil=>simp [pathJet]
  | cons s p ih=>
      simp only [pathJet]
      apply Finset.sum_congr rfl
      intro j hj
      rw [actualOldStepJetReadEq432 U V X x s j (h _ (by simp [actualOldJetStoredReads432])),
        ih _ _ (fun e he=>h e (by simp [actualOldJetStoredReads432,he]))]

/-- Local comparison only on the actual finite signed stored reads.
A proof-only completion outside those reads is identical on both
sides, and does not replace the actual original numerical jet. -/
theorem actualOldLocalPathJetDeltaOne432(U V:Config n)(X:Link n→Mat2)(x:Site n)(p:List Step)(B ε:ℝ)
    (hB:0≤B)(hε:0≤ε)(hX:∀e,‖X e‖≤B)
    (h:∀e∈actualOldJetStoredReads432 x p,‖fundamental (U e)-fundamental (V e)‖≤ε ∧
      ‖fundamental ((U e)⁻¹)-fundamental ((V e)⁻¹)‖≤ε):
    ‖pathJet U X x p 1-pathJet V X x p 1‖≤(p.length:ℝ)^2*B*ε:=by
  classical
  let W:Config n:=fun e=>if e∈actualOldJetStoredReads432 x p then V e else U e
  have he: pathJet V X x p 1=pathJet W X x p 1:=actualOldPathJetReadEq432 V W X x p 1 (by
    intro e he; simp [W,he])
  rw [he]
  apply actualOldPathJetDeltaOne432 U W X x p B ε hB hε hX
  intro e
  by_cases he:e∈actualOldJetStoredReads432 x p
  · simpa [W,he] using h e he
  · simp [W,he,hε]
end
end XuGap.ActualNativePathJetPrice851
#print axioms XuGap.ActualNativePathJetPrice851.actualOldLocalPathJetDeltaOne432
