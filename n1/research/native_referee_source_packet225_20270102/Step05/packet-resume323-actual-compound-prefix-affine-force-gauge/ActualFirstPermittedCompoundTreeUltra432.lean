import ActualFirstPermittedHardTreeUltra432

/-! ActualPermittedCompoundTreePath432 exact original physical generated path -/

/-! Actual compound physical tree path. Contract fixed hard cell
trees to MID; the actual chosen MID order supplies exactly the
second links. Each raw path moves inside the same fixed local
tree from the true incoming endpoint to the next outgoing
second link, then crosses that link once. No new tree is fitted
at each visited site, and numerical path reads remain untouched. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
local instance : BEq Step := instBEqOfDecidableEq
open scoped BigOperators
variable (N:ℕ+)

/-- Physical second-link exit of a MID oriented edge. Positive
exits its odd root by first half, negative exits directly odd. -/
def actualCompoundExit432 : Step→Option (Fin 4)
  | .inl i=>some i
  | .inr _=>none

/-- Physical second-link entry in the next hard cell. -/
def actualCompoundEntry432 : Step→Option (Fin 4)
  | .inl _=>none
  | .inr i=>some i

/-- One actual inter-cell edge is precisely the designated SECOND
fine link, not an arbitrary connecting edge or both halves. -/
theorem actualCompoundSecondCrossEnd432 (m:Paper.Lattice N)(s:Step):
    actualOccupiedPaperEnd
      (actualHardCellEncode432 N m (actualHardEntryBits432 (actualCompoundExit432 s))) s=
      actualHardCellEncode432 N (actualOccupiedPaperEnd m s)
        (actualHardEntryBits432 (actualCompoundEntry432 s)):=by
  rcases s with i|i
  · simp [actualCompoundExit432,actualCompoundEntry432,actualHardEntryBits432,
      actualHardCellEncodeSingle432,actualHardCellEncodeZero432,actualOccupiedPaperEnd,
      actualFirstOddHardSiteTwice432 N]
  · simp [actualCompoundExit432,actualCompoundEntry432,actualHardEntryBits432,
      actualHardCellEncodeSingle432,actualHardCellEncodeZero432,actualOccupiedPaperEnd]
    have he:=actualFirstOddHardSiteTwice432 N (m-Paper.unitStep i) i
    rw [sub_add_cancel] at he
    rw [he]
    abel

theorem actualCompoundSecondCrossRead432 (m:Paper.Lattice N)(s:Step):
    actualOccupiedPaperPositiveRead
      (actualHardCellEncode432 N m (actualHardEntryBits432 (actualCompoundExit432 s))) s=
      secondLink N (actualOccupiedPaperPositiveRead m s):=by
  rcases s with i|i
  · simp [actualCompoundExit432,actualHardEntryBits432,actualHardCellEncodeSingle432,
      actualOccupiedPaperPositiveRead,secondLink]
  · simp [actualCompoundExit432,actualHardEntryBits432,actualHardCellEncodeZero432,
      actualOccupiedPaperPositiveRead,secondLink,actualOccupiedPaperEnd]
    have he:=actualFirstOddHardSiteTwice432 N (m-Paper.unitStep i) i
    rw [sub_add_cancel] at he
    rw [he]
    congr 1
    abel

/-- Actual endpoint hard entry index after traversing the MID
path. Empty path retains incoming entry (normally none at root). -/
def actualCompoundEndEntry432 (entry:Option (Fin 4)):List Step→Option (Fin 4)
  | []=>entry
  | s::p=>actualCompoundEndEntry432 (actualCompoundEntry432 s) p

/-- Actual physical path through the true fixed local trees and
the MID tree's designated second links. This stops at the true
entry vertex of the final MID cell. -/
def actualCompoundThrough432 (tag:ActualFixedHardTreeTag432 N)
    (m:Paper.Lattice N)(entry:Option (Fin 4)):List Step→List Step
  | []=>[]
  | s::p=>
    actualHardEntryRoute432 N tag m entry (actualHardEntryBits432 (actualCompoundExit432 s))++
      [s]++actualCompoundThrough432 tag (actualOccupiedPaperEnd m s)
        (actualCompoundEntry432 s) p

def actualCompoundFullRoute432 (tag:ActualFixedHardTreeTag432 N)
    (m:Paper.Lattice N)(entry:Option (Fin 4))(p:List Step)(ε:ActualHardCellBits432):List Step:=
  actualCompoundThrough432 N tag m entry p++
    actualHardEntryRoute432 N tag (actualOccupiedPaperRouteEnd m p)
      (actualCompoundEndEntry432 entry p) ε

theorem actualCompoundEntryAppend432 (entry:Option (Fin 4))(p q:List Step):
    actualCompoundEndEntry432 entry (p++q)=
      actualCompoundEndEntry432 (actualCompoundEndEntry432 entry p) q:=by
  induction p generalizing entry with
  | nil=>rfl
  | cons s p ih=>simp [actualCompoundEndEntry432,ih]

theorem actualCompoundThroughAppend432 (tag:ActualFixedHardTreeTag432 N)
    (m:Paper.Lattice N)(entry:Option (Fin 4))(p q:List Step):
    actualCompoundThrough432 N tag m entry (p++q)=
      actualCompoundThrough432 N tag m entry p++
      actualCompoundThrough432 N tag (actualOccupiedPaperRouteEnd m p)
        (actualCompoundEndEntry432 entry p) q:=by
  induction p generalizing m entry with
  | nil=>rfl
  | cons s p ih=>
    simp [actualCompoundThrough432,actualCompoundEndEntry432,
      actualOccupiedPaperRouteEnd,ih,List.append_assoc]

theorem actualCompoundThroughEnd432 (tag:ActualFixedHardTreeTag432 N)
    (m:Paper.Lattice N)(entry:Option (Fin 4))(p:List Step):
    actualOccupiedPaperRouteEnd (actualHardCellEncode432 N m (actualHardEntryBits432 entry))
      (actualCompoundThrough432 N tag m entry p)=
      actualHardCellEncode432 N (actualOccupiedPaperRouteEnd m p)
        (actualHardEntryBits432 (actualCompoundEndEntry432 entry p)):=by
  induction p generalizing m entry with
  | nil=>rfl
  | cons s p ih=>
    simp only [actualCompoundThrough432,actualReferencePhysicalRouteAppend432,
      actualOccupiedPaperRouteEnd,actualHardEntryRouteEnd432,
      actualCompoundSecondCrossEnd432,actualCompoundEndEntry432]
    exact ih _ _

theorem actualCompoundFullRouteEnd432 (tag:ActualFixedHardTreeTag432 N)
    (m:Paper.Lattice N)(entry:Option (Fin 4))(p:List Step)(ε:ActualHardCellBits432):
    actualOccupiedPaperRouteEnd (actualHardCellEncode432 N m (actualHardEntryBits432 entry))
      (actualCompoundFullRoute432 N tag m entry p ε)=
      actualHardCellEncode432 N (actualOccupiedPaperRouteEnd m p) ε:=by
  unfold actualCompoundFullRoute432
  rw [actualReferencePhysicalRouteAppend432,actualCompoundThroughEnd432,
    actualHardEntryRouteEnd432]

/-- Any prefix has completed a definite number of actual MID
edges and then a prefix inside that one hard cell. Its exact
representation is the same fixed hard route to the resulting
physical bit coordinate; every numerical read is unaffected. -/
theorem actualCompoundFullRoutePrefixDecomp432
    (tag:ActualFixedHardTreeTag432 N)(m:Paper.Lattice N)(entry:Option (Fin 4))
    (p:List Step)(ε:ActualHardCellBits432)(k:ℕ):
    ∃j≤p.length,∃ε':ActualHardCellBits432,
      (actualCompoundFullRoute432 N tag m entry p ε).take k=
        actualCompoundFullRoute432 N tag m entry (p.take j) ε':=by
  induction p generalizing m entry k with
  | nil=>
    let a:=actualHardEntryRoute432 N tag m entry ε
    let x:=actualOccupiedPaperRouteEnd (actualHardCellEncode432 N m (actualHardEntryBits432 entry)) (a.take k)
    refine ⟨0,by simp,actualHardCellBits432 N x,?_⟩
    have h:=actualHardEntryRoutePrefix432 N tag m entry ε k
    simp [actualCompoundFullRoute432,actualCompoundThrough432,
      actualOccupiedPaperRouteEnd,actualCompoundEndEntry432,x,a,h.2]
  | cons s p ih=>
    let a:=actualHardEntryRoute432 N tag m entry (actualHardEntryBits432 (actualCompoundExit432 s))
    let b:=actualCompoundFullRoute432 N tag (actualOccupiedPaperEnd m s)
      (actualCompoundEntry432 s) p ε
    have he:actualCompoundFullRoute432 N tag m entry (s::p) ε=a++[s]++b:=by
      simp [actualCompoundFullRoute432,actualCompoundThrough432,actualCompoundEndEntry432,
        actualOccupiedPaperRouteEnd,a,b,List.append_assoc]
    by_cases hk:k≤a.length
    · let x:=actualOccupiedPaperRouteEnd
        (actualHardCellEncode432 N m (actualHardEntryBits432 entry)) (a.take k)
      refine ⟨0,by simp,actualHardCellBits432 N x,?_⟩
      have h:=actualHardEntryRoutePrefix432 N tag m entry
        (actualHardEntryBits432 (actualCompoundExit432 s)) k
      rw [he,List.append_assoc,List.take_append_of_le_length hk]
      simp [List.take_append_of_le_length hk,actualCompoundFullRoute432,
        actualCompoundThrough432,actualOccupiedPaperRouteEnd,actualCompoundEndEntry432,x,a,h.2]
    · have hk':a.length+1≤k:=by omega
      obtain ⟨j,hj,ε',h⟩:=ih (actualOccupiedPaperEnd m s) (actualCompoundEntry432 s)
        (k-(a.length+1))
      refine ⟨j+1,by simp; omega,ε',?_⟩
      rw [he,List.append_assoc,List.take_append]
      have ha:a.take k=a:=List.take_of_length_le (by omega)
      rw [ha,List.take_append]
      have hstep:([s]:List Step).take (k-a.length)=[s]:=by
        apply List.take_of_length_le
        simp
        omega
      rw [hstep,show k-a.length-[s].length=k-(a.length+1) by simp;omega]
      change a++([s]++b.take (k-(a.length+1)))=_
      dsimp only [b]
      rw [h]
      simp [actualCompoundFullRoute432,actualCompoundThrough432,
        actualCompoundEndEntry432,actualOccupiedPaperRouteEnd,a,List.append_assoc]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualCompoundSecondCrossRead432
#print axioms Step17Source.Occupied.HardTwo.actualCompoundFullRouteEnd432
#print axioms Step17Source.Occupied.HardTwo.actualCompoundFullRoutePrefixDecomp432

/-! ActualPermittedCompoundForestCore432 exact original physical generated path -/

/-! Exact generated genuine first compound physical forest from
fixed hard coordinate-order channel and actual MID block tags.
The paths are actual unique tree routes, not arbitrary auxiliary
repair forests. The proof establishes its physical root and
literal prefix certificates consumed by measured determinant. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
local instance : BEq Step := instBEqOfDecidableEq
variable (N M:ℕ+) (L:ℕ)

def actualPermittedCompoundRoot432 (cutN:Paper.Lattice N)(x:Paper.Lattice (N*2)):
    Paper.Lattice (N*2):=
  Paper.fineSite (actualPermittedMIDTreeRoot432 N M L cutN (hardMidParent N x))

def actualPermittedCompoundRoute432 (hL:0<L)(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (x:Paper.Lattice (N*2)):List Step:=
  let m:=hardMidParent N x
  actualCompoundFullRoute432 N hardTag
    (actualPermittedMIDTreeRoot432 N M L cutN m) none
    (actualPermittedMIDTreeRoute432 N M L hL cutN midTag m)
    (actualHardCellBits432 N x)

theorem actualPermittedCompoundRouteEnd432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (x:Paper.Lattice (N*2)):
    actualOccupiedPaperRouteEnd (actualPermittedCompoundRoot432 N M L cutN x)
      (actualPermittedCompoundRoute432 N M L hL cutN hardTag midTag x)=x:=by
  unfold actualPermittedCompoundRoot432 actualPermittedCompoundRoute432
  dsimp
  rw [←actualHardCellEncodeZero432,←show actualHardEntryBits432 none=0 from rfl,
    actualCompoundFullRouteEnd432,
    actualPermittedMIDTreeRouteEnd432 N M L hL hNM]
  exact actualHardCellDecodeEncode432 N x

theorem actualPermittedCompoundRootPath432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (x:Paper.Lattice (N*2))(hx:actualPermittedCompoundRoot432 N M L cutN x=x):
    actualPermittedCompoundRoute432 N M L hL cutN hardTag midTag x=[]:=by
  let u:=actualMIDCellParent432 N M L cutN (hardMidParent N x)
  have hx':x=Paper.fineSite (actualFirstMIDRootGrid432 N M L cutN u):=hx.symm
  have hm:=actualPermittedMIDTreeOnRoot432 N M L hL hNM cutN midTag u
  unfold actualPermittedCompoundRoute432
  dsimp
  rw [hx',hardMidParent_fineSite,hm.1,hm.2,
    ←actualHardCellEncodeZero432 N (actualFirstMIDRootGrid432 N M L cutN u),
    actualHardCellEncodeBits432]
  simp [actualCompoundFullRoute432,actualCompoundThrough432,actualCompoundEndEntry432,
    actualOccupiedPaperRouteEnd,actualHardEntryRoute432,actualHardLocalRouteZero432]

/-- Exact actual generated tree at fixed hard channel and chosen
ordinary MID tag. No independent per-site path generation. -/
def actualPermittedCompoundForest432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M):
    ActualStationaryPaperTree (N*2) where
  root:=actualPermittedCompoundRoot432 N M L cutN
  route:=actualPermittedCompoundRoute432 N M L hL cutN hardTag midTag
  endpoint:=actualPermittedCompoundRouteEnd432 N M L hL hNM cutN hardTag midTag
  root_path:=actualPermittedCompoundRootPath432 N M L hL hNM cutN hardTag midTag


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualPermittedCompoundForest432
