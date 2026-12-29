import XuGap.Sprint19FiniteColumns

/-! Original Integrand §3 zero cross-covariance on a complete joined
component roster, using literally the original symmetrized principal
inverse columns. The supplying component support must already contain
each actual window and its actual query geometry; no selected assignment
or positivity of the covariance is asserted here. -/
noncomputable section
namespace XuGap.MagneticGrid
open Matrix Finset
open XuGap.Sprint19
variable {I G R C : Type*} [DecidableEq G] [Fintype R]

structure OriginalJoinedWindowSupport944 (w:Windows I G) (C:Type*) where
  component : I → C
  support : C → Finset G
  window : ∀ i,w.patch i ⊆ support (component i)
  separated : ∀ c d,c≠d→Disjoint (support c) (support d)

theorem originalActualJoinedEntryZero944 (w:Windows I G)
    (J:OriginalJoinedWindowSupport944 w C) (A:Rows G R) (i j:I)
    (h:J.component i≠J.component j):
    w.entry A i (w.loc j)=0:=by
  have hj:w.loc j∈J.support (J.component j):=J.window j (w.center j)
  have hnot:w.loc j∉w.patch i:=by
    intro hi
    exact (Finset.disjoint_left.mp (J.separated _ _ h)) (J.window i hi) hj
  simp [Windows.entry,hnot]

theorem originalActualJoinedCovarianceZero944 (w:Windows I G)
    (J:OriginalJoinedWindowSupport944 w C) (A:Rows G R) (i j:I)
    (h:J.component i≠J.component j):
    w.cov A i j=0:=by
  simp [Windows.cov,originalActualJoinedEntryZero944 w J A i j h,
    originalActualJoinedEntryZero944 w J A j i h.symm]

variable {I₁ I₂:Type*}

/-- The two component blocks are the original restriction of the SAME
joint covariance, not new independently chosen inverses. -/
theorem originalActualJoinedCovarianceBlocks944
    (w:Windows (I₁⊕I₂) G) (J:OriginalJoinedWindowSupport944 w C) (A:Rows G R)
    (h:∀ i:I₁,∀ j:I₂,J.component (Sum.inl i)≠J.component (Sum.inr j)):
    w.cov A=Matrix.fromBlocks
      (fun i j:I₁=>w.cov A (Sum.inl i) (Sum.inl j))
      (0:Matrix I₁ I₂ ℝ) (0:Matrix I₂ I₁ ℝ)
      (fun i j:I₂=>w.cov A (Sum.inr i) (Sum.inr j)):=by
  ext i j
  cases i <;> cases j
  · rfl
  · simp [originalActualJoinedCovarianceZero944 w J A _ _ (h _ _)]
  · simp [originalActualJoinedCovarianceZero944 w J A _ _ (h _ _).symm]
  · rfl

#print axioms originalActualJoinedEntryZero944
#print axioms originalActualJoinedCovarianceZero944
#print axioms originalActualJoinedCovarianceBlocks944
end XuGap.MagneticGrid
