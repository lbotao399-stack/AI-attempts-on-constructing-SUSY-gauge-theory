import ActualOldRawPhysicalTagWeightMove432
import ActualOldNativeCenteredBoxPushforward432

/-! Actual literal original ordered J-fold centered box
tag transport under signed physical axes. No periodic
reduction of lifted sample labels and no deduplication
of the ordered input tuples. Source-only. -/
namespace XuGap
open scoped BigOperators
noncomputable section
variable (L:ℕ)(p:Equiv.Perm (Fin 4))(sgn:Fin 4→Bool)

def actualOldSignedDigit432(s:Bool)(d:Fin L):Fin L:=
  if s then d else d.rev

theorem actualOldSignedDigit_invol432(s:Bool)(d:Fin L):
    actualOldSignedDigit432 L s (actualOldSignedDigit432 L s d)=d:=by
  cases s <;> simp [actualOldSignedDigit432]

def actualOldSignedCenteredBoxEquiv432:ActualOldBoxDigit432 L≃ActualOldBoxDigit432 L where
  toFun d j:=actualOldSignedDigit432 L (sgn(p.symm j)) (d(p.symm j))
  invFun d i:=actualOldSignedDigit432 L (sgn i) (d(p i))
  left_inv d:=by funext i;simp [actualOldSignedDigit_invol432]
  right_inv d:=by funext j;simp [actualOldSignedDigit_invol432]

/-- Actual odd digit center: signed reflection d↦L−1−d
negates the true centered lift exactly. No half-cell shift. -/
theorem actualOldSignedCenteredBoxLift432
    (hL:0<L)(hOdd:2*(L/2)=L-1)(d:ActualOldBoxDigit432 L)(j:Fin 4):
    ((actualOldSignedCenteredBoxEquiv432 L p sgn d j).val:ℤ)-((L/2:ℕ):ℤ)=
      if sgn(p.symm j) then (d(p.symm j)).val-((L/2:ℕ):ℤ)
      else -((d(p.symm j)).val-((L/2:ℕ):ℤ)):=by
  by_cases h:sgn(p.symm j)
  · simp [actualOldSignedCenteredBoxEquiv432,actualOldSignedDigit432,h]
  · simp [actualOldSignedCenteredBoxEquiv432,actualOldSignedDigit432,h,Fin.rev]
    have hd:((d(p.symm j)).val)<L:=(d _).isLt
    omega

variable (J:ℕ)
def actualOldSignedCenteredDrawEquiv432:
    (Fin J→ActualOldBoxDigit432 L)≃(Fin J→ActualOldBoxDigit432 L) where
  toFun d i:=actualOldSignedCenteredBoxEquiv432 L p sgn (d i)
  invFun d i:=(actualOldSignedCenteredBoxEquiv432 L p sgn).symm (d i)
  left_inv d:=by funext i;simp
  right_inv d:=by funext i;simp

def actualOldSignedSmoothedOffsetEquiv432:
    ActualOldSmoothedOffset432 L J≃ActualOldSmoothedOffset432 L J:=
  actualOldSignedCenteredBoxEquiv432 (J*(L-1)+1) p sgn

/-- Exact finite decoder square of original J-fold uniform
ordered tuple pushforward and actual lifted sample label.
Reflection of sum is J(L−1) minus original sum. -/
theorem actualOldSignedCenteredBoxDecodeMove432(hL:0<L)
    (d:Fin J→ActualOldBoxDigit432 L):
    actualOldCenteredBoxDrawDecode432 L J hL (actualOldSignedCenteredDrawEquiv432 L p sgn J d)=
      actualOldSignedSmoothedOffsetEquiv432 L p sgn J (actualOldCenteredBoxDrawDecode432 L J hL d):=by
  funext j
  apply Fin.ext
  by_cases h:sgn(p.symm j)
  · simp [actualOldCenteredBoxDrawDecode432,actualOldSignedCenteredDrawEquiv432,
      actualOldSignedSmoothedOffsetEquiv432,actualOldSignedCenteredBoxEquiv432,
      actualOldSignedDigit432,h]
  · simp [actualOldCenteredBoxDrawDecode432,actualOldSignedCenteredDrawEquiv432,
      actualOldSignedSmoothedOffsetEquiv432,actualOldSignedCenteredBoxEquiv432,
      actualOldSignedDigit432,h,Fin.rev]
    have hd:∀i:Fin J,(d i (p.symm j)).val≤L-1:=fun i=>Nat.le_pred_of_lt (d i _).isLt
    rw [←Finset.sum_sub_distrib (fun i _=>hd i)]
    simp [Finset.sum_const,nsmul_eq_mul]
    omega

theorem actualOldSignedCenteredSmoothingWeightMove432(hL:0<L)
    (b:ActualOldSmoothedOffset432 L J):
    actualOldCenteredBoxSmoothingWeight432 L J hL
      (actualOldSignedSmoothedOffsetEquiv432 L p sgn J b)=
      actualOldCenteredBoxSmoothingWeight432 L J hL b:=
  actualOldBoxPushWeightMove432
    (actualOldSignedCenteredDrawEquiv432 L p sgn J)
    (actualOldSignedSmoothedOffsetEquiv432 L p sgn J)
    (actualOldCenteredBoxDrawDecode432 L J hL) (actualOldCenteredBoxDrawDecode432 L J hL)
    (actualOldSignedCenteredBoxDecodeMove432 L p sgn J hL) b

end
end XuGap
