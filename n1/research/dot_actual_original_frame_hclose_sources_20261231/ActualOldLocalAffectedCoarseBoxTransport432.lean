import OriginalActualAffectedCoarseBoxPrice851

/-! Localized original affected coarse transport: physical hBox only for true nonzero source coefficient and own assigned target. No global fallback eligibility demanded. Source-only. -/
namespace XuGap.ActualAffectedCoarseBoxPrice851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851 ActualSixPhysicalRows851
 ActualAffectedNativeCoarseSource851 ActualAffectedOwnedPathPrice851 ActualVeryLargeSeedPrice851
 ActualCompleteFineReserve851
open scoped BigOperators Matrix
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq B][DecidableEq C]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

omit [Fintype K] [DecidableEq C] in
/-- General actual coarse positive source comparison on the true
physical assigned target list. The coefficient P is the literal
coarseCoef on doubled coarse coordinates; the same lemma also
receives the direct identity column for a coarse chord row. -/
theorem actualOldCoarseBoxTransportLocal432 {J:Type}(A:Finset J)(Af:Finset F)(Ab:Finset B)
    (P:(C×Fin 3)→J→ℝ)(source:J→ℝ)(box:C→Finset F)(bd:C→Finset B)(k W Brow Bcol Lfr Lfc Lnr Lnc:ℝ)
    (hk:0≤k)(hW:0≤W)(ht:0≤X.t)(hBr:0≤Brow)(hBc:0≤Bcol)(hLfr:0≤Lfr)(hLfc:0≤Lfc)(hLnr:0≤Lnr)(hLnc:0≤Lnc)
    (hSource:∀ j∈A,|source j|≤∑ z:C×Fin 3,|P z j| * chord (X.coarseGroup z.1))
    (hBox:∀ j∈A,∀ z:C×Fin 3,P z j≠0→chord (X.coarseGroup z.1)≤fineBoxValue X box k z+noiseBoxValue X bd z)
    (hProw:∀ j∈A,∑ z:C×Fin 3,|P z j|≤Brow)(hPcol:∀ z:C×Fin 3,∑ j∈A,|P z j|≤Bcol)
    (hFr:∀ z:C×Fin 3,∑ p:F,|fineBoxCoef box k p z|≤Lfr)
    (hFc:∀ p∈Af,X.t<chord (X.fineGroup p) → ∑ z:C×Fin 3,|fineBoxCoef box k p z|≤Lfc)
    (hNr:∀ z:C×Fin 3,∑ b:B,|noiseBoxCoef bd b z|≤Lnr)
    (hNc:∀ b∈Ab,2*W*X.t<chord (X.noiseGroup b) → ∑ z:C×Fin 3,|noiseBoxCoef bd b z|≤Lnc)
    (hPathF:∀ j∈A,∀ p:F,p∉Af→X.t<chord (X.fineGroup p) → ∀ z:C×Fin 3,P z j=0 ∨ fineBoxCoef box k p z=0)
    (hPathN:∀ j∈A,∀ b:B,b∉Ab→2*W*X.t<chord (X.noiseGroup b) → ∀ z:C×Fin 3,P z j=0 ∨ noiseBoxCoef bd b z=0):
    (∑ j∈A,|source j|)≤
      X.t*(Brow*Lfr)*(A.card:ℝ)+(Bcol*Lfc)*(∑ p∈S X∩Af,chord (X.fineGroup p))+
      (2*W*X.t)*(Brow*Lnr)*(A.card:ℝ)+(Bcol*Lnc)*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b)):=by
  classical
  have hf:=actualOwnedAffectedPrice P (fineBoxCoef box k) A Af (fineBoxValue X box k)
    (fun p:F=>chord (X.fineGroup p)) X.t Brow Bcol Lfr Lfc ht hBr hBc hLfr hLfc
    (fun _=>Real.sqrt_nonneg _) (actualFineBoxSource X box k hk) hProw hPcol hFr hFc hPathF
  have hn:=actualOwnedAffectedPrice P (noiseBoxCoef bd) A Ab (noiseBoxValue X bd)
    (fun b:B=>chord (X.noiseGroup b)) (2*W*X.t) Brow Bcol Lnr Lnc (by positivity) hBr hBc hLnr hLnc
    (fun _=>Real.sqrt_nonneg _) (actualNoiseBoxSource X bd) hProw hPcol hNr hNc hPathN
  have hs:Af.filter (fun p=>X.t<chord (X.fineGroup p))=S X∩Af:=by
    ext p; simp [S,ActualFailedSelectorWitnessPrice851.strong,and_comm]
  rw [hs] at hf
  change _≤(2*W*X.t)*(Brow*Lnr)*(A.card:ℝ)+(Bcol*Lnc)*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b)) at hn
  calc
    _≤∑ j∈A,∑ z:C×Fin 3,|P z j| * chord (X.coarseGroup z.1):=Finset.sum_le_sum hSource
    _≤∑ j∈A,∑ z:C×Fin 3,|P z j| * (|fineBoxValue X box k z|+|noiseBoxValue X bd z|):=by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro z _
      by_cases hz:P z j=0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left
          ((hBox j hj z hz).trans (add_le_add (le_abs_self _) (le_abs_self _))) (abs_nonneg _)
    _≤_:=by simp only [mul_add,Finset.sum_add_distrib]; linarith only [hf,hn]

end
end XuGap.ActualAffectedCoarseBoxPrice851
