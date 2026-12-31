import ActualOldRegisteredFineBoxRoster432
import OriginalActualTypedSeedGeometry851

/-! Literal actual original coarse Box row/column registration.
All fine and coarse physical indices counted in their true
centered chart. Fine column O_J(L^-2), fine row O_J(L²)
when k=C_J/L²; noise boundary row four, column fixed.
No volume, no new fit, no extra signed-channel count. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualCenteredCellLabelCount851 XuGap.ActualOwnerAnchorCount851
  XuGap.ActualCoarseBoxColumnCount851 XuGap.ActualAffectedCoarseBoxPrice851
  XuGap.ActualTypedSeedBall851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
local notation "I" => Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=RegisteredComplement M.val)

theorem actualOldNativeSiteInjective432:
    Function.Injective (toNativeSite (m:=M.val)):=by
  intro x y h
  apply nativeCenteredDigitInjective 1 (by decide) (by simp)
  apply Prod.ext
  · simpa [nativeCenteredParent,toNativeSite] using h
  · exact Subsingleton.elim _ _

theorem actualOldRegisteredFaceAnchorInjective432:
    Function.Injective (fun q:C=>(toNativeSite q.1,(orderedFaceAxis q.2 0,orderedFaceAxis q.2 1))):=by
  intro p q h
  apply actualOldSharpRegisteredFaceEmbed432.injective
  have hs:=actualOldNativeSiteInjective432 (congrArg Prod.fst h)
  have hi:=congrArg (fun w=>w.2.1) h
  have hj:=congrArg (fun w=>w.2.2) h
  unfold actualOldSharpRegisteredFaceEmbed432 actualOldSharpRegisteredFaceKey432
  simp [hs,hi,hj]

theorem actualOldRegisteredBoxFineColumn432
    (X:I)(hFine:∀p,X.fx p=p.1)
    (hCoarse:∀q,X.cx q=q.1 ∧ X.cμ q=orderedFaceAxis q.2 0 ∧ X.cν q=orderedFaceAxis q.2 1)
    (L R:ℕ)(k:ℝ)(hk:0≤k)(p:F):
    ∑z:C×Fin 3,|fineBoxCoef (actualOldRegisteredFineBox432 L R) k p z|≤
      3*k*(256*(1+(R:ℝ))^4):=by
  apply actualFineBoxColumnCount X _ k (R:ℝ) L p hk (by positivity)
  · simpa [nativeCoarseAnchor,hCoarse] using actualOldRegisteredFaceAnchorInjective432 (M:=M)
  · intro q hp
    have hh: nativeSupDist (nativeCenteredParent (m:=M.val) L p.1)
        (toNativeSite q.1)≤R:=(Finset.mem_filter.mp hp).2
    simpa [hFine p,nativeCoarseAnchor,(hCoarse q).1] using (show
      (nativeSupDist (nativeCenteredParent (m:=M.val) L p.1) (toNativeSite q.1):ℝ)≤(R:ℝ) by exact_mod_cast hh)

theorem actualOldRegisteredBoundaryNear432(q:C)(b:B)
    (hb:b∈actualOldCoarseBoundarySet432 q):
    nativeSupDist (toNativeSite b.1) (toNativeSite q.1)≤1:=by
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hb
  fin_cases i
  · simp [actualOldCoarseBoundaryRead432,nativeSupSelf]
  · simp only [actualOldCoarseBoundaryRead432,Matrix.cons_val_one,Matrix.cons_val_zero]
    rw [nativeSupSymm]
    exact coarseAdvanceNear _ _
  · simp only [actualOldCoarseBoundaryRead432,Matrix.cons_val_two,Matrix.cons_val_zero]
    rw [nativeSupSymm]
    exact coarseAdvanceNear _ _
  · simp [actualOldCoarseBoundaryRead432,nativeSupSelf]

theorem actualOldRegisteredBoxNoiseColumn432
    (X:I)(hBond:∀b,X.bond b=b)
    (hCoarse:∀q,X.cx q=q.1 ∧ X.cμ q=orderedFaceAxis q.2 0 ∧ X.cν q=orderedFaceAxis q.2 1)
    (b:B):
    ∑z:C×Fin 3,|noiseBoxCoef actualOldCoarseBoundarySet432 b z|≤3*(256*(1+(1:ℝ))^4):=by
  apply actualNoiseBoxColumnCount X actualOldCoarseBoundarySet432 1 b (by norm_num)
  · simpa [nativeCoarseAnchor,hCoarse] using actualOldRegisteredFaceAnchorInjective432 (M:=M)
  · intro q hb
    have h:=actualOldRegisteredBoundaryNear432 q b hb
    simpa [nativeCoarseAnchor,hBond b,(hCoarse q).1] using
      (show (nativeSupDist (toNativeSite b.1) (toNativeSite q.1):ℝ)≤1 by exact_mod_cast h)

theorem actualOldRegisteredBoxNoiseRow432(z:C×Fin 3):
    ∑b:B,|noiseBoxCoef actualOldCoarseBoundarySet432 b z|≤4:=by
  classical
  unfold noiseBoxCoef
  simp only [apply_ite abs,abs_one,abs_zero,←Finset.sum_filter]
  rw [show Finset.univ.filter (fun b:B=>b∈actualOldCoarseBoundarySet432 z.1)=
    actualOldCoarseBoundarySet432 z.1 by ext b; simp]
  have h:(actualOldCoarseBoundarySet432 z.1).card≤4:=by
    unfold actualOldCoarseBoundarySet432
    exact Finset.card_image_le.trans (by simp)
  simpa [Finset.sum_const,nsmul_eq_mul] using (show
    ((actualOldCoarseBoundarySet432 z.1).card:ℝ)≤4 by exact_mod_cast h)

end Step17Source.Occupied.Marked
