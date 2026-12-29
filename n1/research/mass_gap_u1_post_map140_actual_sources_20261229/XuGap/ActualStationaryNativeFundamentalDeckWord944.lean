import XuGap.ActualStationaryFundamentalDeckWord944
import XuGap.ActualStationaryFundamentalPath944

/-! Exact native application of the original fundamental signed
deck-word correction. Every raw forward edge, winding and orientation
comes from the actual Config/forwardQuery, not a free fitted word. -/
namespace XuGap.ActualStationaryNativeFundamentalDeckWord944
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.NativePTransitions947
open XuGap.ActualStationaryNativeColorDeck948
open XuGap.ActualStationaryNativePhysicalStep948
open XuGap.ActualStationaryFundamentalPath944
open XuGap.ActualStationaryFundamentalDeckWord944
open XuGap.ActualStationaryPathQueryRead948
noncomputable section
variable {n:ℕ} [NeZero n]

def actualDeckEdge (A:Config n) (x:FlatSite n) (s:Step):DeckEdge:=
  let q:=forwardQuery x s
  ⟨A q,wind q.1 q.2,(turnStep s).2⟩

theorem actualAbsorbedStep (A:Config n) (x:FlatSite n) (s:Step):
    absorbed (actualDeckEdge A x s)=fundamentalStep (seam A) x s:=by
  unfold absorbed actualDeckEdge fundamentalStep carry
  by_cases hs:(turnStep s).2=true
  · simp only [forwardQuery,hs,if_true,seam]
    rfl
  · have hfalse:(turnStep s).2=false:=Bool.eq_false_of_not_eq_true hs
    simp only [forwardQuery,hfalse,Bool.false_eq_true,if_false,seam]
    rfl

def actualDeckRoster (A:Config n):FlatSite n→List Step→List DeckEdge
 | _,[]=>[]
 | x,s::l=>actualDeckEdge A x s::actualDeckRoster A (torusShift n x (stepVector s)) l

theorem actualAbsorbedPath (A:Config n) (x:FlatSite n) (l:List Step):
    absorbedWord (actualDeckRoster A x l)=fundamentalPath (seam A) x l:=by
  induction l generalizing x with
  | nil=>rfl
  | cons s l ih=>
    simp only [actualDeckRoster,absorbedWord,fundamentalPath,pathProduct]
    rw [actualAbsorbedStep,ih]
    rfl

theorem actualFundamentalEndpointWord (A:Config n) (x:FlatSite n) (l:List Step) (k:Shift):
    gammaSU k*fundamentalPath (seam A) x l*(gammaSU (finalDeck k (actualDeckRoster A x l)))⁻¹=
      centerSU^(wordExponent k (actualDeckRoster A x l))*physicalWord k (actualDeckRoster A x l):=by
  rw [←actualAbsorbedPath]
  exact word_endpoint k _

end
end XuGap.ActualStationaryNativeFundamentalDeckWord944
#print axioms XuGap.ActualStationaryNativeFundamentalDeckWord944.actualAbsorbedStep
#print axioms XuGap.ActualStationaryNativeFundamentalDeckWord944.actualAbsorbedPath
#print axioms XuGap.ActualStationaryNativeFundamentalDeckWord944.actualFundamentalEndpointWord
