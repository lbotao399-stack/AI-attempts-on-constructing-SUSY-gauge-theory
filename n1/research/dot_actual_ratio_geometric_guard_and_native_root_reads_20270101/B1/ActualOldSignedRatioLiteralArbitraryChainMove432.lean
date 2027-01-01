import ActualOldSignedRatioPhysicalBlockExtract432
import ActualOldRatioOriginalCompleteColorExponent432
import ActualOldPhysicalRatioArbitraryMayerChainRegroup432

/-! True signed native original arbitrary-list ratio
physical chain. Each transformed physical link e has the
actual copied-field signed coordinate rotation R(e), and
each old physical link is p(e). The exact full -E list
and terminal G are the immutable original chain. Complete
all-color sum (not selected arbitrary scalar subset) moves.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col"=>Link N.val×Fin 3
local notation "Mat"=>Matrix (Fin 3) (Fin 3) ℝ
variable (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)(Ubar:Config N.val)
local notation "P"=>actualOldPhysicalSignedCoordinateO432 cut h Ubar
local notation "p"=>actualOldSignedNativeStoredEquiv432 cut h
local notation "R" e=>actualOldSignedStoredColorBlock432 cut h Ubar e
local notation "Bl" A e f=>actualOldRatioPhysicalColorBlock432 A e f

/-- Same actual original physical list, retaining every
ordered intermediate node, with its own signed physical
coordinate block inserted as proof data only. -/
def actualOldSignedRatioChainWithFrames432(A E:Matrix Col Col ℝ)
    (i j:Link N.val):List(Link N.val)→List(Mat×Mat)
  | []=>[(Bl A (p i) (p j),R j)]
  | k::ks=>(Bl (-E) (p i) (p k),R k)::
      actualOldSignedRatioChainWithFrames432 A E k j ks

theorem actualOldSignedRatioChainFramesOriginal432(A E:Matrix Col Col ℝ)
    (i j:Link N.val)(l:List(Link N.val)):
    XuGap.ActualGeneratedComponentIntegrated851.actualOldRatioChainMatrices432
      (actualOldSignedRatioChainWithFrames432 cut h Ubar A E i j l)=
      actualOldRatioPhysicalFactorList432 A E (p i) (p j) (l.map p):=by
  induction l generalizing i with
  | nil=>rfl
  | cons k ks ih=>simp [actualOldSignedRatioChainWithFrames432,
      XuGap.ActualGeneratedComponentIntegrated851.actualOldRatioChainMatrices432,
      actualOldRatioPhysicalFactorList432,ih]

theorem actualOldSignedRatioChainFramesLast432(A E:Matrix Col Col ℝ)
    (i j:Link N.val)(l:List(Link N.val)):
    XuGap.ActualGeneratedComponentIntegrated851.actualOldRatioChainLastRotation432 (R i)
      (actualOldSignedRatioChainWithFrames432 cut h Ubar A E i j l)=R j:=by
  induction l generalizing i with
  | nil=>rfl
  | cons k ks ih=>simp [actualOldSignedRatioChainWithFrames432,
      XuGap.ActualGeneratedComponentIntegrated851.actualOldRatioChainLastRotation432,ih]

theorem actualOldSignedRatioChainFramesOrthogonal432(A E:Matrix Col Col ℝ)
    (i j:Link N.val)(l:List(Link N.val)):
    XuGap.ActualGeneratedComponentIntegrated851.actualOldRatioChainOrthogonal432 (R i)
      (actualOldSignedRatioChainWithFrames432 cut h Ubar A E i j l):=by
  induction l generalizing i with
  | nil=>
    refine ⟨actualOldSignedStoredColorBlockL432 cut h Ubar i,
      actualOldSignedStoredColorBlockR432 cut h Ubar i,?_⟩
    intro k hk
    have he:k=(Bl A (p i) (p j),R j):=by simpa [actualOldSignedRatioChainWithFrames432] using hk
    subst k
    exact ⟨actualOldSignedStoredColorBlockL432 cut h Ubar j,actualOldSignedStoredColorBlockR432 cut h Ubar j⟩
  | cons k ks ih=>
    refine ⟨actualOldSignedStoredColorBlockL432 cut h Ubar i,
      actualOldSignedStoredColorBlockR432 cut h Ubar i,?_⟩
    intro q hq
    rcases List.mem_cons.mp (by simpa [actualOldSignedRatioChainWithFrames432] using hq) with hq|hq
    · subst q
      exact ⟨actualOldSignedStoredColorBlockL432 cut h Ubar k,actualOldSignedStoredColorBlockR432 cut h Ubar k⟩
    · exact (ih k).2.2 q hq

variable (A A' E E':Matrix Col Col ℝ)
variable (hA:A'=P*A*P.transpose)(hE:E'=P*E*P.transpose)

theorem actualOldSignedRatioChainFramesMoved432(i j:Link N.val)(l:List(Link N.val)):
    XuGap.ActualGeneratedComponentIntegrated851.actualOldRatioChainMovedMatrices432 (R i)
      (actualOldSignedRatioChainWithFrames432 cut h Ubar A E i j l)=
      actualOldRatioPhysicalFactorList432 A' E' i j l:=by
  induction l generalizing i with
  | nil=>
    simpa [actualOldSignedRatioChainWithFrames432,
      XuGap.ActualGeneratedComponentIntegrated851.actualOldRatioChainMovedMatrices432,
      actualOldRatioPhysicalFactorList432] using
      (actualOldSignedRatioPhysicalMatrixMove432 cut h Ubar A A' hA i j).symm
  | cons k ks ih=>
    simp only [actualOldSignedRatioChainWithFrames432,
      XuGap.ActualGeneratedComponentIntegrated851.actualOldRatioChainMovedMatrices432,
      actualOldRatioPhysicalFactorList432,List.cons.injEq]
    exact ⟨(actualOldSignedRatioPhysicalNegativeBlockMove432 cut h Ubar E E' hE i k).symm,ih k⟩

/-- Exact summed full physical color-chain bilinear
numerical exponent source, with the true signed transformed
full -E path and terminal actual G. Entire chain support
and actual finite all-color roster still required for Mayer
selection regroup, no termwise covariance. -/
theorem actualOldSignedRatioLiteralChainMatrixMove432(i j:Link N.val)(l:List(Link N.val)):
    (actualOldRatioPhysicalFactorList432 A' E' i j l).prod=
      R i*(actualOldRatioPhysicalFactorList432 A E (p i) (p j) (l.map p)).prod*(R j).transpose:=by
  rw [←actualOldSignedRatioChainFramesMoved432 cut h Ubar A A' E E' hA hE i j l,
    XuGap.ActualGeneratedComponentIntegrated851.actualOldRatioChainMovedProd432
      (R i) (actualOldSignedRatioChainWithFrames432 cut h Ubar A E i j l)
      (actualOldSignedRatioChainFramesOrthogonal432 cut h Ubar A E i j l),
    actualOldSignedRatioChainFramesOriginal432,actualOldSignedRatioChainFramesLast432]

end
end Step17Source.Occupied.Marked
