import OriginalActualAffectedNativeFineSource851
import OriginalActualAffectedOwnedPathPrice851
import OriginalActualCompleteFineReserve851

/-! Actual numerical fine contribution to original (10.14): literal
native M_f followed by the actual direct/transported curvature source.
True assigned affected anchors × six slots, actual strong local fine
faces × three color slots. The pre-L M_f sender row price is multiplied
by the true curvature column once after affected targets are summed. -/
namespace XuGap.ActualAffectedNativeFineBound851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851 ActualSixPhysicalRows851
 ActualCompleteFineReserve851 ActualAffectedNativeFineSource851 ActualAffectedOwnedPathPrice851
open scoped BigOperators Matrix
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def affectedSlots (Aff:Finset C):Finset (CC C):=Aff.product Finset.univ

def sourceSlots (Af:Finset F):Finset (F×Fin 3):=Af.product Finset.univ

omit [Fintype B] [Fintype K] [DecidableEq C] in
theorem actualAffectedMfPrice (Af:Finset F)(Aff:Finset C)(Brow Bfine Lrow Lcol:ℝ)
    (ht:0≤X.t)(hBr:0≤Brow)(hB:0≤Bfine)(_hLr:0≤Lrow)(hLc:0≤Lcol)
    (hMrow:∀ q∈affectedSlots Aff,∑ p:FC F,|X.M (.inl p) q|≤Brow)
    (hMcol:∀ p:FC F,∑ q:CC C,|X.M (.inl p) q|≤Bfine)
    (hellRow:∀ p:F,∀ a:Fin 3,∑ z:F×Fin 3,|X.ell (p,a) z|≤Lrow)
    (hellCol:∀ z:F×Fin 3,∑ p:F×Fin 3,|X.ell p z|≤Lcol)
    (hPath:∀ q∈affectedSlots Aff,∀ z:F×Fin 3,z.1∉Af→X.t<chord (X.fineGroup z.1) →
      ∀ p:FC F,X.M (.inl p) q=0 ∨ fineCoef X z p=0):
    (∑ q∈affectedSlots Aff,∑ p:FC F,|X.M (.inl p) q| * |X.eval.fine p|)≤
      X.t*(Brow*max (Real.sqrt X.cd) Lrow)*(6*(Aff.card:ℝ))+
      (Bfine*(Real.sqrt X.cd+Lcol))*(3*(∑ p∈S X∩Af,chord (X.fineGroup p))):=by
  classical
  let R:=affectedSlots Aff
  let O:=sourceSlots Af
  have hMlocal:∀ p:FC F,∑ q∈R,|X.M (.inl p) q|≤Bfine:=by
    intro p
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>abs_nonneg _)).trans (hMcol p)
  have hPath':∀ q∈R,∀ z:F×Fin 3,z∉O→X.t<chord (X.fineGroup z.1) →
      ∀ p:FC F,X.M (.inl p) q=0 ∨ fineCoef X z p=0:=by
    intro q hq z hz
    apply hPath q hq z
    simpa [O,sourceSlots] using hz
  have hh:=actualOwnedAffectedPrice (fun p:FC F=>fun q:CC C=>X.M (.inl p) q) (fineCoef X) R O X.eval.fine
    (fun z:F×Fin 3=>chord (X.fineGroup z.1)) X.t Brow Bfine (max (Real.sqrt X.cd) Lrow) (Real.sqrt X.cd+Lcol)
    ht hBr hB (le_trans (Real.sqrt_nonneg _) (le_max_left _ _)) (add_nonneg (Real.sqrt_nonneg _) hLc)
    (fun _=>Real.sqrt_nonneg _) (actualFineSource X) hMrow hMlocal
    (fun p=>fineCoefRow X p Lrow hellRow) (fun z _ _=>fineCoefColumn X z Lcol hellCol) hPath'
  have hcard:(R.card:ℝ)=6*(Aff.card:ℝ):=by
    simp [R,affectedSlots,Finset.card_product,Fintype.card_prod]
    ring
  have hset:O.filter (fun z=>X.t<chord (X.fineGroup z.1))=(S X∩Af).product (Finset.univ:Finset (Fin 3)):=by
    ext z
    simp [O,sourceSlots,S,ActualFailedSelectorWitnessPrice851.strong,and_comm]
  have hsum:(∑ z∈(S X∩Af).product (Finset.univ:Finset (Fin 3)),chord (X.fineGroup z.1))=
      3*(∑ p∈S X∩Af,chord (X.fineGroup p)):=by
    calc
      _=∑ p∈S X∩Af,∑ _c:Fin 3,chord (X.fineGroup p):=Finset.sum_product' _ _ _
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul,Finset.mul_sum]
  rw [hcard,hset,hsum] at hh
  exact hh

end
end XuGap.ActualAffectedNativeFineBound851
#print axioms XuGap.ActualAffectedNativeFineBound851.actualAffectedMfPrice
