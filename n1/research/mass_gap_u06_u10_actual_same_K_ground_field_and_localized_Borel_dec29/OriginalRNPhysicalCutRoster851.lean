import XuGap.OriginalRNPhysicalSymbolRoster851
namespace XuGap.NativeSchwartz
noncomputable section
open Set
abbrev OriginalRNPhysicalCutIndex851 (I:Type):=OriginalRNPhysicalSymbolIndex851 I⊕ℕ
variable {I:Type} [Encodable I] (P:I→Momentum→Momentum)

def originalRNPhysicalCutSymbol851:OriginalRNPhysicalCutIndex851 I→FourMomentum→ℂ
  | .inl e=>originalRNPhysicalSymbol851 P e
  | .inr n=>energySymbol n

omit [Encodable I] in
theorem originalRNPhysicalCutBounded851 (e:OriginalRNPhysicalCutIndex851 I):
    BoundedSymbol (originalRNPhysicalCutSymbol851 P e):=by
  cases e with
  | inl e=>exact originalRNPhysicalSymbolBounded851 P e
  | inr n=>exact energySymbol_bounded _

omit [Encodable I] in
theorem originalRNPhysicalCutApprox851 (e:OriginalRNPhysicalCutIndex851 I):
    ActualCompactApprox (originalRNPhysicalCutSymbol851 P e):=by
  cases e with
  | inl e=>exact originalRNPhysicalSymbolApprox851 P e
  | inr n=>exact actualCompactApprox_cut _

def originalRNPhysicalCutCode851 (n:ℕ):OriginalRNPhysicalCutIndex851 I:=
  (Encodable.decode n).getD (.inr 0)
def originalRNPhysicalCutFamily851 (n:ℕ):FourMomentum→ℂ:=
  originalRNPhysicalCutSymbol851 P (originalRNPhysicalCutCode851 n)

theorem originalRNPhysicalCutFamilyBounded851 (n:ℕ):BoundedSymbol (originalRNPhysicalCutFamily851 P n):=
  originalRNPhysicalCutBounded851 P _
theorem originalRNPhysicalCutFamilyApprox851 (n:ℕ):ActualCompactApprox (originalRNPhysicalCutFamily851 P n):=
  originalRNPhysicalCutApprox851 P _

variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H) (B:ℕ→H→L[ℂ]H)
def originalRNPhysicalCutSeedEval851 : ℕ⊕OriginalRNPhysicalCutIndex851 I→H→L[ℂ]H
  | .inl n=>B n
  | .inr e=>S.read (originalRNPhysicalCutSymbol851 P e)
def originalRNPhysicalCutSeed851 (n:ℕ):H→L[ℂ]H:=
  originalRNPhysicalCutSeedEval851 P S B ((Encodable.decode n).getD (.inl 0))
def originalRNPhysicalCutSeedCode851 (e:OriginalRNPhysicalCutIndex851 I):ℕ:=
  Encodable.encode (.inr e:ℕ⊕OriginalRNPhysicalCutIndex851 I)
def originalRNPhysicalCutFamilyIdx851 (n:ℕ):ℕ:=
  originalRNPhysicalCutSeedCode851 (originalRNPhysicalCutCode851 (I:=I) n)

theorem originalRNPhysicalCutFamilyRead851 (n:ℕ):
    originalRNPhysicalCutSeed851 P S B (originalRNPhysicalCutFamilyIdx851 (I:=I) n)=S.read (originalRNPhysicalCutFamily851 P n):=by
  unfold originalRNPhysicalCutSeed851 originalRNPhysicalCutFamilyIdx851 originalRNPhysicalCutSeedCode851
  rw [Encodable.encodek]
  rfl

theorem originalRNPhysicalCutSeedOld851 (n:ℕ):
    originalRNPhysicalCutSeed851 P S B (Encodable.encode (.inl n:ℕ⊕OriginalRNPhysicalCutIndex851 I))=B n:=by
  unfold originalRNPhysicalCutSeed851
  rw [Encodable.encodek]
  rfl

theorem originalRNPhysicalCutSeed_center851 [CompleteSpace H] (Z:H→L[ℂ]H)
    (hB:∀ n,Commute Z (B n)) (hU:∀ x,Commute Z (S.U x)) (n:ℕ):
    Commute Z (originalRNPhysicalCutSeed851 P S B n):=by
  unfold originalRNPhysicalCutSeed851
  generalize ((Encodable.decode (α:=ℕ⊕OriginalRNPhysicalCutIndex851 I) n).getD (.inl 0))=e
  rcases e with k|k
  · exact hB k
  · exact actualSectorsReadComm S Z hU (originalRNPhysicalCutBounded851 P k)

#print axioms originalRNPhysicalCutFamilyBounded851
#print axioms originalRNPhysicalCutFamilyApprox851
#print axioms originalRNPhysicalCutFamilyRead851
#print axioms originalRNPhysicalCutSeedOld851
#print axioms originalRNPhysicalCutSeed_center851
end
end XuGap.NativeSchwartz
