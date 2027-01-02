import ActualOldNativeDetActualSelectedNormalization432
import ActualOldNativeDetCanonicalAllReserves432
import ActualOldNativeGramUpperFromWeightedUnified432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPrincipalPathPower851 XuGap.ActualPhysicalWindowDecay851
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualSelectedCovarianceDerived851 XuGap.ActualRowColQuadratic851
  XuGap.ActualResolventExponential851
open MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.Operator
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L
variable {Seed R:Type}[Fintype Seed][Fintype R]
local instance (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool) :
    DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree) := Classical.decEq _

theorem actualOldNativeDetActualSelectedNormalizationRadius432
    (hLfit:0<L)(hNM:N.val=L*M.val)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (tree:Link N.val→Bool)(A:Rows Col R)(m ρ B:ℝ)
    (hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)
    (hL:(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A-
      m•(1:Matrix Col Col ℝ)).PosSemidef)
    (haR:∀i,∑j,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)
    (haC:∀j,∑i,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)


    (Aflat:Rows Col R)
    (hLf:(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) Aflat-
      m•(1:Matrix Col Col ℝ)).PosSemidef)
    (haRf:∀i,∑j,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) Aflat) i j≤B)
    (haCf:∀j,∑i,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) Aflat) i j≤B)
    (hRadius:Classical.choose (actualOldNativeDetCanonicalAllReserves432 N M L hLfit hNM m ρ B hm hm1 hρ hB)≤r)
    (sg:ℝ)(hsg:0<sg):
    let G:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A
    let Gflat:=fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L (fun x:Empty=>Empty.elim x) r tree) Aflat
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    let F:ℝ:=(∑e:Link N.val,actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O (.localPair e))+
      (∑i:Col,∑'k:ℕ,∑x:Col,∑p:Fin k→Col,actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O (.windowTail false i x k p))+
      (∑i:Col,∑'k:ℕ,∑x:Col,∑p:Fin k→Col,actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O (.windowTail true i x k p))+
      (∑'k:ℕ,∑i:Col,∑p:Fin k→Col,actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O (.covarianceTail i k p))
    let nActive:=(actualOldNativeActiveLinks432 N M L sites r tree).card
    let nFrozen:=(actualOldNativeFrozenLinks432 N M L sites r tree).card
    let nNonTree:=(actualOldNativeNonTreeLinks432 N tree).card
    sg^nActive*Real.sqrt ((actualOldOrdinaryNativeWindows432 N M L sites r tree).cov A).det=
      (sg^nNonTree*(Real.sqrt Gflat.det)⁻¹)*(sg^nFrozen)⁻¹*Real.exp (-F):=by
  classical
  let M0:=B+2
  have hM:m<M0:=by dsimp [M0];linarith
  have hs:=Classical.choose_spec (actualOldNativeDetCanonicalAllReserves432 N M L hLfit hNM m ρ B hm hm1 hρ hB)
  have hr:200≤r:=hs.1.trans hRadius
  have hRes:=hs.2 r hRadius
  let sites0:Empty→Finset (NativeSite M.val):=Empty.elim
  have hU:=actualOldNativeGramUpperFromWeighted432 N M L sites r tree A ρ B hρ.le haR haC
  have hUf:=actualOldNativeGramUpperFromWeighted432 N M L sites0 r tree Aflat ρ B hρ.le haRf haCf
  exact actualOldNativeDetActualSelectedNormalization432 N M L hLfit hNM sites r hr tree A m M0 ρ B hm hM hρ hB
    hL hU haR haC Aflat hLf hUf haRf haCf (by simpa only [mul_assoc] using hRes.1) sg hsg hRes.2.2.2.2 hRes.2.2.2.1
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetActualSelectedNormalizationRadius432
