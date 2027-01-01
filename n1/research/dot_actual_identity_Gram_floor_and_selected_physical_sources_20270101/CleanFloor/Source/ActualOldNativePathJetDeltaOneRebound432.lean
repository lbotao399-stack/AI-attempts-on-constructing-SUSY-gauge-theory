import ActualOldNativePathJetDeltaZeroRebound432

namespace XuGap.ActualNativePathJetPrice851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldPathJetConsOne432(U:Config n)(X:Link n→Mat2)(x:Site n)(s:Step)(p:List Step):
    pathJet U X x (s::p) 1=
      stepJet U X x s 0*pathJet U X (stepEnd x s) p 1+
      stepJet U X x s 1*pathJet U X (stepEnd x s) p 0:=by
  norm_num [pathJet,Finset.sum_range_succ]

theorem actualOldPathJetDeltaOne432(U V:Config n)(X:Link n→Mat2)(x:Site n)(p:List Step)(B ε:ℝ)
    (hB:0≤B)(hε:0≤ε)(hX:∀e,‖X e‖≤B)
    (h:∀e:Link n,‖fundamental (U e)-fundamental (V e)‖≤ε ∧
      ‖fundamental ((U e)⁻¹)-fundamental ((V e)⁻¹)‖≤ε):
    ‖pathJet U X x p 1-pathJet V X x p 1‖≤(p.length:ℝ)^2*B*ε:=by
  induction p generalizing x with
  | nil=>simp [pathJet]
  | cons s p ih=>
    rw [actualOldPathJetConsOne432,actualOldPathJetConsOne432]
    rw [show
      stepJet U X x s 0*pathJet U X (stepEnd x s) p 1+
        stepJet U X x s 1*pathJet U X (stepEnd x s) p 0-
        (stepJet V X x s 0*pathJet V X (stepEnd x s) p 1+
        stepJet V X x s 1*pathJet V X (stepEnd x s) p 0)=
      (stepJet U X x s 0*pathJet U X (stepEnd x s) p 1-
        stepJet V X x s 0*pathJet V X (stepEnd x s) p 1)+
      (stepJet U X x s 1*pathJet U X (stepEnd x s) p 0-
        stepJet V X x s 1*pathJet V X (stepEnd x s) p 0) by abel]
    have hzero:=actualOldPathJetDeltaZero432 U V X (stepEnd x s) p B ε hB hε hX h
    have hu0:‖pathJet U X (stepEnd x s) p 0‖≤1:=by simpa using actualPathJetPrice U X (stepEnd x s) p 0 B hB hX
    have hu1:‖pathJet U X (stepEnd x s) p 1‖≤(p.length:ℝ)*B:=by simpa using actualPathJetPrice U X (stepEnd x s) p 1 B hB hX
    have hv0:‖stepJet V X x s 0‖≤1:=by simpa using actualStepJetPrice V X x s 0 B hB hX
    have hv1:‖stepJet V X x s 1‖≤B:=by simpa using actualStepJetPrice V X x s 1 B hB hX
    calc
      _≤_:=norm_add_le _ _
      _≤(ε*((p.length:ℝ)*B)+1*((p.length:ℝ)^2*B*ε))+
          (B*ε*1+B*((p.length:ℝ)*ε)):=by
        apply add_le_add
        · apply (actualOldJetProductDelta432 _ _ _ _).trans
          exact add_le_add (mul_le_mul (actualOldStepJetDeltaZero432 U V X x s ε h) hu1 (norm_nonneg _) hε)
            (mul_le_mul hv0 (ih _) (norm_nonneg _) zero_le_one)
        · apply (actualOldJetProductDelta432 _ _ _ _).trans
          exact add_le_add (mul_le_mul (actualOldStepJetDeltaOne432 U V X x s B ε hε hX h) hu0 (norm_nonneg _) (mul_nonneg hB hε))
            (mul_le_mul hv1 hzero (norm_nonneg _) hB)
      _=_:=by simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; ring

end
end XuGap.ActualNativePathJetPrice851
#print axioms XuGap.ActualNativePathJetPrice851.actualOldPathJetDeltaOne432
