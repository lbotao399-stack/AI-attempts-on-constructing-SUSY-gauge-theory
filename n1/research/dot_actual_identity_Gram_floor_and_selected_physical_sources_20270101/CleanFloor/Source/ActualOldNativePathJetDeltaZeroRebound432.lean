import ActualOldNativeStepJetDeltaRebound432
namespace XuGap.ActualNativePathJetPrice851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n:ℕ}[NeZero n]
theorem actualOldPathJetConsZero432(U:Config n)(X:Link n→Mat2)(x:Site n)(s:Step)(p:List Step):
    pathJet U X x (s::p) 0=stepJet U X x s 0*pathJet U X (stepEnd x s) p 0:=by
  norm_num [pathJet,Finset.sum_range_succ]
set_option maxHeartbeats 1200000 in
theorem actualOldPathJetDeltaZero432(U V:Config n)(X:Link n→Mat2)(x:Site n)(p:List Step)(B ε:ℝ)
    (hB:0≤B)(hε:0≤ε)(hX:∀e,‖X e‖≤B)
    (h:∀e:Link n,‖fundamental (U e)-fundamental (V e)‖≤ε ∧
      ‖fundamental ((U e)⁻¹)-fundamental ((V e)⁻¹)‖≤ε):
    ‖pathJet U X x p 0-pathJet V X x p 0‖≤(p.length:ℝ)*ε:=by
  induction p generalizing x with
  | nil=>simp [pathJet]
  | cons s p ih=>
    rw [actualOldPathJetConsZero432,actualOldPathJetConsZero432]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    have hu:‖pathJet U X (stepEnd x s) p 0‖≤1:=by simpa using actualPathJetPrice U X (stepEnd x s) p 0 B hB hX
    have hv:‖stepJet V X x s 0‖≤1:=by simpa using actualStepJetPrice V X x s 0 B hB hX
    calc
      _≤‖stepJet U X x s 0-stepJet V X x s 0‖*‖pathJet U X (stepEnd x s) p 0‖+
        ‖stepJet V X x s 0‖*‖pathJet U X (stepEnd x s) p 0-pathJet V X (stepEnd x s) p 0‖:=
        actualOldJetProductDelta432 _ _ _ _
      _≤ε*1+1*((p.length:ℝ)*ε):=by
        apply add_le_add
        · exact mul_le_mul (actualOldStepJetDeltaZero432 U V X x s ε h) hu (norm_nonneg _) hε
        · exact mul_le_mul hv (ih _) (norm_nonneg _) zero_le_one
      _= _:=by ring

end
end XuGap.ActualNativePathJetPrice851
#print axioms XuGap.ActualNativePathJetPrice851.actualOldPathJetDeltaZero432
