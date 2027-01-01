import ActualOldRegisteredOrdinaryInputCoreUnified432
import ActualOldRegisteredMixedGaugeCoreUnified432

/-! Exact literal old registered same-level ell, ell', Mn and N color
blocks at the original true field slots. No positivity or selected
submatrix covariance assumed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
local notation "Ad" => actualOldNativeAdjointReal432
variable {n m:ℕ} [NeZero n] [NeZero m]
variable (S:ActualDiagonalPoleSplit) (step:ActualOrdinaryHistoryStep)
  (c:ActualOrdinaryRowConstants)
theorem actualOldRegisteredMnGaugeBlock432 (W:Config m)(g:Site m→SU2)
    (R:ℕ)(a:RegisteredBond m)(b:RegisteredFace m)(j:Fin 2):
    Matrix.of (fun i k=>registeredMn S step c (actualOldLocalGaugeField432 g W) R (a,i) (b,j,k))=
    Ad (g a.1)*Matrix.of (fun i k=>registeredMn S step c W R (a,i) (b,j,k))*(Ad (g b.1))ᵀ:=by
  exact actualOldGaugeCanonicalCoefficientBlock432
    (restrictActualRealMomentum (actualOrdinaryMn S step c)) W g R a.1 b.1 a.2 (registeredDoubledFace b.2 j)

theorem actualOldRegisteredNGaugeBlock432 (W:Config m)(g:Site m→SU2)
    (R:ℕ)(a:Site m)(I:HistComplement)(b:RegisteredFace m)(j:Fin 2):
    Matrix.of (fun i k=>registeredN S step c (actualOldLocalGaugeField432 g W) R (a,I,i) (b,j,k))=
    Ad (g a)*Matrix.of (fun i k=>registeredN S step c W R (a,I,i) (b,j,k))*(Ad (g b.1))ᵀ:=by
  exact actualOldGaugeCanonicalCoefficientBlock432
    (restrictActualRealMomentum (actualOrdinaryN S step c)) W g R a b.1 I (registeredDoubledFace b.2 j)

theorem actualOldRegisteredOutEllGaugeBlock432 (W:Config m)(g:Site m→SU2)
    (R:ℕ)(a b:RegisteredFace m):
    Matrix.of (fun i k=>registeredOutEll S step c (actualOldLocalGaugeField432 g W) R (a,i) (b,k))=
    Ad (g a.1)*Matrix.of (fun i k=>registeredOutEll S step c W R (a,i) (b,k))*(Ad (g b.1))ᵀ:=by
  exact actualOldGaugeCanonicalCoefficientBlock432
    (restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step)
      c.σout c.cdout c.outRoot)) W g R a.1 b.1 a.2 b.2

theorem actualOldRegisteredFineEllGaugeBlock432 (v:ActualPhysicalRowScalars)
    (U Ubar:Config n)(W:Config m)(Q:RegisteredBond m→SU2)(g:Site n→SU2)
    (R:ℕ)(a b:RegisteredFace n):
    Matrix.of (fun i k=>(registeredOrdinaryInput S step c v (actualOldLocalGaugeField432 g U) Ubar W Q R).ell (a,i) (b,k))=
    Ad (g a.1)*Matrix.of (fun i k=>(registeredOrdinaryInput S step c v U Ubar W Q R).ell (a,i) (b,k))*(Ad (g b.1))ᵀ:=by
  exact actualOldGaugeCanonicalCoefficientBlock432
    (restrictActualRealMomentum (actualEllSymbol S c.σfine c.cdfine c.fineRoot)) U g R a.1 b.1 a.2 b.2

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredMnGaugeBlock432
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredNGaugeBlock432
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredOutEllGaugeBlock432
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredFineEllGaugeBlock432
