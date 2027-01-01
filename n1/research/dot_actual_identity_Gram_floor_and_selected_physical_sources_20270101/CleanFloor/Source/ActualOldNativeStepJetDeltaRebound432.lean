import OriginalActualNativePathJetPrice851

/-! Actual old native signed path jet comparison on the same literal
stored route and strike. No synthetic differentiation or norm per
unstruck link: the original physical unitary price is retained. -/
namespace XuGap.ActualNativePathJetPrice851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldJetProductDelta432(A A' B B':Mat2):
    ‖A*B-A'*B'‖≤‖A-A'‖*‖B‖+‖A'‖*‖B-B'‖:=by
  rw [show A*B-A'*B'=(A-A')*B+A'*(B-B') by noncomm_ring]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

theorem actualOldStepJetDeltaZero432(U V:Config n)(X:Link n→Mat2)(x:Site n)(s:Step)(ε:ℝ)
    (h:∀e:Link n,‖fundamental (U e)-fundamental (V e)‖≤ε ∧
      ‖fundamental ((U e)⁻¹)-fundamental ((V e)⁻¹)‖≤ε):
    ‖stepJet U X x s 0-stepJet V X x s 0‖≤ε:=by
  cases s with
  | inl j=>simpa [stepJet] using (h (x,j)).1
  | inr j=>simpa [stepJet] using (h (retreat x j,j)).2

theorem actualOldStepJetDeltaOne432(U V:Config n)(X:Link n→Mat2)(x:Site n)(s:Step)(B ε:ℝ)
    (hε:0≤ε)(hX:∀e,‖X e‖≤B)
    (h:∀e:Link n,‖fundamental (U e)-fundamental (V e)‖≤ε ∧
      ‖fundamental ((U e)⁻¹)-fundamental ((V e)⁻¹)‖≤ε):
    ‖stepJet U X x s 1-stepJet V X x s 1‖≤B*ε:=by
  cases s with
  | inl j=>
    simp only [stepJet,pow_one,←mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul (hX _) (h _).1 (norm_nonneg _) (le_trans (norm_nonneg _) (hX (x,j))))
  | inr j=>
    simp only [stepJet,pow_one,←sub_mul,norm_neg]
    rw [mul_comm B ε]
    exact (norm_mul_le _ _).trans (mul_le_mul (h _).2 (by simpa only [norm_neg] using hX (retreat x j,j))
      (norm_nonneg _) hε)

end
end XuGap.ActualNativePathJetPrice851
#print axioms XuGap.ActualNativePathJetPrice851.actualOldStepJetDeltaOne432
