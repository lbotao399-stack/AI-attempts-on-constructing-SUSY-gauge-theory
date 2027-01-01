import B7ActualOldRatioProjectedFactorAffineRadius432
import B7ActualOldNativeProjectedColumnNearCard432
import OriginalActualRatioHalfWeightChain851

/-! Direct actual nonzero weighted ratio factor locality from
actual original full affine factor source and the literal
separate complete other physical metadata packet. This
supplies true root-hit near predicate, not independent
numerical scalar or discarded zero-labelled tests.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeH2OwnerJoin851
  XuGap.ActualRatioHalfWeightChain851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{I Seed:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (R:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (cutC:Paper.Lattice M)(tc rsel:ℝ)
local notation "Col"=>ActualOldFineCol432 N.val
local notation "a" q=>nativeCenteredParent (m:=M.val) step.L q.1.1
local notation "P"=>actualA0NativeStationaryPatchRadius432 step
local notation "B"=>actualOldAffinePotentialDiameterBound432 (step:=step) R
local notation "rad"=>actualOldOrdinaryWindowRadius432 step.L r
local notation "DG"=>((B+1)/2)/step.L+1
local notation "DE"=>((B+rad+1)/2)/step.L+1
local notation "pad"=>actualOldAffineProjectedNativePadded432 T cutC R sites r tree tc rsel
variable (hLift:∀(h:ActualFirstSignedChannel432)(x:I)(i:Fin 4),
    |(T.sites h).lift x i|≤(P:ℤ))
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "Rows0"=>actualOldOrdinarySelectedRowsOnPhysicalChartTotal432 T steps row v cutC R
  sites r tree UF dchart cfrozen χfrozen
local notation "w"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "Gram"=>fullSelectedGram w Rows0
local notation "O"=>actualOldReversePhysicalAllWindows432 (N:=N) step.L r
local notation "E"=>Gram*actualSymCovariance Gram O-1

/-- Separate literal original additional factor-specific
physical reads (true guards, extra raw/held/aux/seed/negative
tests). Do NOT populate by an arbitrary larger global domain;
actual complete source equality/containment must be proved.
This union retains all actual zero-valued factor read labels. -/
variable (extraE extraG:Col→Col→Finset (NativeSite M.val))

def actualOldRatioCompleteDefectFactorProjectedRead432(q k:Col):Finset (NativeSite M.val):=
  actualOldAffineProjectedPacket432 T
    (actualOldRatioProjectedDefectFactorAffine432 T R sites r tree cutC tc rsel q k)∪extraE q k

def actualOldRatioCompleteGramFactorProjectedRead432(q k:Col):Finset (NativeSite M.val):=
  actualOldAffineProjectedPacket432 T
    (actualOldRatioProjectedTerminalGramAffine432 T R sites r tree cutC tc rsel q k)∪extraG q k

variable (D X:ℕ)
variable (hPad:∀j x,x∈actualOldAffineProjectedPacket432 T (pad j)→nativeSupDist (a j) x≤D)
variable (hExtraE:∀q k,(E q k≠0)→∀x∈extraE q k,nativeSupDist (a q) x≤X)
variable (hExtraG:∀q k,Gram q k≠0→∀x∈extraG q k,nativeSupDist (a q) x≤X)
variable (d:Col→Col→ℝ)(ρ:ℝ)

/-- This is exactly the hGeom premise of the strict generic
root-hit entry mass on the actual original positive half
defect matrix, with a true native projected near ball. No
upper bound on numerical curvature or derivative inferred. -/
theorem actualOldRatioCompleteDefectFactorRootLocality432(q k:Col)(o:NativeSite M.val)
    (ho:o∈actualOldRatioCompleteDefectFactorProjectedRead432 T R sites r tree cutC tc rsel extraE q k)
    (hn:halfWeight d ρ E q k≠0):
    q∈actualOldNativeProjectedColumnNear432 N M step.L o (max (max DG DE+D) X):=by
  have he:E q k≠0:=by
    intro hz
    exact hn (by simp [halfWeight,hz])
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases Finset.mem_union.mp ho with ho|ho
  · exact (actualOldRatioProjectedDefectFactorRadius432 T R sites r tree cutC tc rsel hLift
      steps row v UF dchart cfrozen χfrozen D hPad q k he o ho).trans (le_max_left _ _)
  · exact (hExtraE q k he o ho).trans (le_max_right _ _)

theorem actualOldRatioCompleteGramFactorRootLocality432(q k:Col)(o:NativeSite M.val)
    (ho:o∈actualOldRatioCompleteGramFactorProjectedRead432 T R sites r tree cutC tc rsel extraG q k)
    (hn:halfWeight d ρ Gram q k≠0):
    q∈actualOldNativeProjectedColumnNear432 N M step.L o (max (DG+D) X):=by
  have he:Gram q k≠0:=by
    intro hz
    exact hn (by simp [halfWeight,hz])
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases Finset.mem_union.mp ho with ho|ho
  · exact (actualOldRatioProjectedTerminalGramFactorRadius432 T R sites r tree cutC tc rsel hLift
      steps row v UF dchart cfrozen χfrozen D hPad q k he o ho).trans (le_max_left _ _)
  · exact (hExtraG q k he o ho).trans (le_max_right _ _)

end
end Step17Source.Occupied.Marked
