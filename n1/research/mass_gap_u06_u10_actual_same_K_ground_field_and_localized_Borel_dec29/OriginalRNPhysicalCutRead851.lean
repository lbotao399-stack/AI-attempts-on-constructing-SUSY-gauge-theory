import XuGap.OriginalRNPhysicalCutRoster851
import XuGap.OriginalRNPhysicalReadCode851
namespace XuGap.NativeSchwartz
noncomputable section
open Set
variable {I:Type} [Encodable I] (P:I→Momentum→Momentum)
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K]
 (S:JointSpectrum H) (T:JointSpectrum K)
 (B:ℕ→H→L[ℂ]H) (R:closure (range B)→K→L[ℂ]K)
 (hRead:∀ n,OriginalRNReadEq851 B R (S.read (originalRNPhysicalCutFamily851 P n))
     (T.read (originalRNPhysicalCutFamily851 P n)))

include hRead in
theorem originalRNPhysicalCutReadCode851 (e:OriginalRNPhysicalCutIndex851 I):
    OriginalRNReadEq851 B R (S.read (originalRNPhysicalCutSymbol851 P e)) (T.read (originalRNPhysicalCutSymbol851 P e)):=by
  simpa only [originalRNPhysicalCutFamily851,originalRNPhysicalCutCode851,Encodable.encodek,Option.getD_some] using hRead (Encodable.encode e)

include hRead in
theorem originalRNPhysicalCutReadOld851 (n:ℕ):
    OriginalRNReadEq851 B R (S.read (originalRNPhysicalSymbolFamily851 P n))
      (T.read (originalRNPhysicalSymbolFamily851 P n)):=
  originalRNPhysicalCutReadCode851 P S T B R hRead (.inl (originalRNPhysicalSymbolCode851 n))

include hRead in
theorem originalRNPhysicalCutRead851 (n:ℕ):
    OriginalRNReadEq851 B R (S.cut n) (T.cut n):=
  originalRNPhysicalCutReadCode851 P S T B R hRead (.inr n)

#print axioms originalRNPhysicalCutReadCode851
#print axioms originalRNPhysicalCutReadOld851
#print axioms originalRNPhysicalCutRead851
end
end XuGap.NativeSchwartz
