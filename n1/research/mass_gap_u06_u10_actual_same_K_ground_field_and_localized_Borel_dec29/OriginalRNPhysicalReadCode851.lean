import XuGap.OriginalRNPhysicalSymbolRoster851
import XuGap.OriginalRNClosureReadOps851
namespace XuGap.NativeSchwartz
noncomputable section
open Set
variable {I:Type} [Encodable I] (P:I→Momentum→Momentum)
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K]
 (S:JointSpectrum H) (T:JointSpectrum K)
 (B:ℕ→H→L[ℂ]H) (R:closure (range B)→K→L[ℂ]K)
 (hRead:∀ n,OriginalRNReadEq851 B R (S.read (originalRNPhysicalSymbolFamily851 P n))
     (T.read (originalRNPhysicalSymbolFamily851 P n)))

include hRead in
theorem originalRNPhysicalReadCode851 (e:OriginalRNPhysicalSymbolIndex851 I):
    OriginalRNReadEq851 B R (S.read (originalRNPhysicalSymbol851 P e)) (T.read (originalRNPhysicalSymbol851 P e)):=by
  simpa only [originalRNPhysicalSymbolFamily851,originalRNPhysicalSymbolCode851,Encodable.encodek,Option.getD_some] using hRead (Encodable.encode e)

include hRead in
theorem originalRNPhysicalReadBand851 (j:ℕ):
    OriginalRNReadEq851 B R (S.resolution.band j) (T.resolution.band j):=
  originalRNPhysicalReadCode851 P S T B R hRead (.inr (.inr (.inr (.inl j))))

include hRead in
theorem originalRNPhysicalReadInverse851 (n:ℕ):
    OriginalRNReadEq851 B R (originalU06Inverse851 S (originalU06Height851 n) (1+(n:ℝ)))
      (originalU06Inverse851 T (originalU06Height851 n) (1+(n:ℝ))):=
  originalRNPhysicalReadCode851 P S T B R hRead (.inr (.inl n))

include hRead in
theorem originalRNPhysicalReadHeat851 (r:ℚ) (hr:0≤r):
    OriginalRNReadEq851 B R (originalU06HeatOp851 S r) (originalU06HeatOp851 T r):=by
  have h:=originalRNPhysicalReadCode851 P S T B R hRead (.inl r)
  simpa [originalRNPhysicalSymbol851,originalU06HeatOp851,max_eq_left (by exact_mod_cast hr:0≤(r:ℝ))] using h

include hRead in
theorem originalRNPhysicalReadWave851 (j:ℕ) (x:OriginalU06RationalMomentum851):
    OriginalRNReadEq851 B R (actualWindowWave S 1 j (originalU06RationalMomentum851 x))
      (actualWindowWave T 1 j (originalU06RationalMomentum851 x)):=by
  unfold actualWindowWave JointSpectrum.move JointSpectrum.U actualEnergyWindow
  rw [←S.mul (translationWave_bounded _) (actualEnergyWindowSymbol_bounded _ _),
      ←T.mul (translationWave_bounded _) (actualEnergyWindowSymbol_bounded _ _)]
  exact originalRNPhysicalReadCode851 P S T B R hRead (.inr (.inr (.inl (j,x))))

include hRead in
theorem originalRNPhysicalReadMove851 (x:OriginalU06RationalMomentum851):
    OriginalRNReadEq851 B R (S.move (originalU06RationalMomentum851 x)) (T.move (originalU06RationalMomentum851 x)):=
  originalRNPhysicalReadCode851 P S T B R hRead (.inr (.inr (.inr (.inr (.inl x)))))

include hRead in
theorem originalRNPhysicalReadMoved851 (i:I) (x:OriginalU06RationalMomentum851):
    OriginalRNReadEq851 B R (S.move (P i (originalU06RationalMomentum851 x))) (T.move (P i (originalU06RationalMomentum851 x))):=
  originalRNPhysicalReadCode851 P S T B R hRead (.inr (.inr (.inr (.inr (.inr (i,x))))))

#print axioms originalRNPhysicalReadCode851
#print axioms originalRNPhysicalReadBand851
#print axioms originalRNPhysicalReadInverse851
#print axioms originalRNPhysicalReadHeat851
#print axioms originalRNPhysicalReadWave851
#print axioms originalRNPhysicalReadMove851
#print axioms originalRNPhysicalReadMoved851
end
end XuGap.NativeSchwartz
