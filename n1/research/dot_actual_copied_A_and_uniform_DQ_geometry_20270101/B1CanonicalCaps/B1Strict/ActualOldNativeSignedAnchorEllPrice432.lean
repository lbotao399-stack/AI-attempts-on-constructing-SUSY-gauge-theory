import ActualOldNativeCanonicalWeightedEllBoth432
import ActualOldNativeSignedParentMetric432
import ActualOldNativeAllChannelCopiedAffineRows432

/-! Actual native signed centered-parent metric transfer for
the exact same registered ell. The original fine contour rate
pays lam/L and the true quotient incurs only exp(lam), independent
of physical volume and all 384 channel labels. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance b1Aff432N2 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1Aff432M2 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1Aff432Metric2 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432

theorem actualOldNativeSignedAnchorEllWeightedRow432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)(v:ActualPhysicalRowScalars)
    (U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)(lam:ℝ)(hlam:0≤lam)
    (hlamm:lam/(step.L:ℝ)≤actualOldHistUniformContourWidth432 J κmin row/4)
    (h:H)(f:RegisteredFace N.val)(c:Fin 3):
    let X:=registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step row v U Ubar W Q R
    let E:=(3*(Fintype.card HistTwo:ℝ)*actualOldHistUniformEllCap432 J κmin row)*
      actualOldNativeLiftGeom432 (actualOldHistUniformContourWidth432 J κmin row/4)
    ∑u:RegisteredFace N.val×Fin 3,|X.ell (f,c) u| *
      Real.exp (lam*dist (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h f.1))
        (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h u.1.1)))≤
      E*Real.exp lam:=by
  intro X E
  have hLp:0<(step.L:ℝ):=by exact_mod_cast step.hL
  obtain ⟨hE,hrows,hcols⟩:=actualOldNativeRegisteredOrdinaryEllWeightedBoth432 J steps hA hJ κmin hmin hκ row hRow
    step v U Ubar W Q R (lam/(step.L:ℝ)) (div_nonneg hlam hLp.le) hlamm
  calc
    _≤∑u:RegisteredFace N.val×Fin 3,
      (|X.ell (f,c) u| *Real.exp ((lam/(step.L:ℝ))*registeredFaceDistance f u.1))*Real.exp lam:=by
        apply Finset.sum_le_sum
        intro u _
        rw [mul_assoc,←Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply Real.exp_le_exp.mpr
        have hd:=actualOldNativeSignedParentMetric432 step.L step.hL hNM h f.1 u.1.1
        rw [actualOldNativeWeakSupSymm432] at hd
        have h1:=mul_le_mul_of_nonneg_left hd hlam
        exact h1.trans_eq (by unfold registeredFaceDistance;ring)
    _≤_:=by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hrows (f,c)) (Real.exp_nonneg _)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedAnchorEllWeightedRow432
