import Step05ActualFirstTrueSignedOwnerGeometry432
import ActualOldNativeGroupSourceFaceCore432
import ActualOldSignedPhysicalFaceEquiv432
import ActualFirstSignedPhysicalStoredRead432

/-! Exact hard2 raw signed physical chord and seed incidence. Reuse
the original arbitrary-size Paper signed positive face chord at
side N*2 centered on the true odd hard pivot (not cutF+1).
The original stored cut remains cutF. Source-only candidate. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
open scoped BigOperators Matrix
variable (N:ℕ+)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "RF"=>RegisteredFace(N*2).val
local notation "H"=>ActualFirstSignedChannel432

/-- Same raw signed field used definitionally by actualFirstRawTaggedAllChannelInput432. -/
def actualFirstRawSignedNativeField432 (cutF:Paper.Lattice(N*2))
    (center:Paper.Lattice N)(h:H)(U:Config(N*2).val):Config(N*2).val:=
  sourceConfig (N*2) cutF (actualFirstSignedFinePullFieldAt432 N h center
    (actualNativeFieldToPaper (N*2) cutF U))

/-- Lower CANONICAL stored face base is distinct from signed
oriented start. Keep actual raw cut and odd hard pivot independent. -/
def actualFirstRawSignedNativeFace432 (cutF:Paper.Lattice(N*2))
    (center:Paper.Lattice N)(h:H)(f:RF):RF:=
  ((siteEquiv (N*2) cutF).symm
    (actualFirstSignedFineSiteAt432 N h center (siteEquiv (N*2) cutF f.1)-
      actualOldSignedPhysicalFaceShift432 (N:=N*2) h f.2),
    actualOldSignedPlaneImage432 h f.2)

def actualFirstRawSignedNativeFaceInv432 (cutF:Paper.Lattice(N*2))
    (center:Paper.Lattice N)(h:H)(f:RF):RF:=
  let I:=actualOldSignedPlaneInv432 h f.2
  ((siteEquiv (N*2) cutF).symm (Paper.fineSite center+
      actualFirstSignedSiteInv432 h (siteEquiv (N*2) cutF f.1+
        actualOldSignedPhysicalFaceShift432 (N:=N*2) h I-Paper.fineSite center)),I)

theorem actualFirstRawSignedFaceLeft432 (cutF:Paper.Lattice(N*2))
    (center:Paper.Lattice N)(h:H)(f:RF):
    actualFirstRawSignedNativeFaceInv432 N cutF center h
      (actualFirstRawSignedNativeFace432 N cutF center h f)=f:=by
  rcases f with ⟨x,I⟩
  simp [actualFirstRawSignedNativeFaceInv432,actualFirstRawSignedNativeFace432,
    actualOldSignedPlaneLeft432,actualFirstSignedFineSiteAt432,actualFirstSignedSiteInv_left432]

theorem actualFirstRawSignedFaceRight432 (cutF:Paper.Lattice(N*2))
    (center:Paper.Lattice N)(h:H)(f:RF):
    actualFirstRawSignedNativeFace432 N cutF center h
      (actualFirstRawSignedNativeFaceInv432 N cutF center h f)=f:=by
  rcases f with ⟨x,I⟩
  simp [actualFirstRawSignedNativeFaceInv432,actualFirstRawSignedNativeFace432,
    actualOldSignedPlaneRight432,actualFirstSignedFineSiteAt432,actualFirstSignedSiteInv_right432] <;> abel

def actualFirstRawSignedFaceEquiv432 (cutF:Paper.Lattice(N*2))(center:Paper.Lattice N)
    (h:H):Equiv.Perm RF where
  toFun:=actualFirstRawSignedNativeFace432 N cutF center h
  invFun:=actualFirstRawSignedNativeFaceInv432 N cutF center h
  left_inv:=actualFirstRawSignedFaceLeft432 N cutF center h
  right_inv:=actualFirstRawSignedFaceRight432 N cutF center h

/-- Paper signed pullback at side N*2 is its original arbitrary
side signed-mid formula centered at fineSite(center).
The auxiliary cut' is only an argument to the old Paper chord
lemma; it is never substituted for actual raw cutF. -/
theorem actualFirstRawNativeFaceChord432 (cutF:Paper.Lattice(N*2))
    (center:Paper.Lattice N)(h:H)(U:Config(N*2).val)(f:RF):
    let F:=actualFirstRawSignedFaceEquiv432 N cutF center h f
    chord (plaquetteGroup (actualFirstRawSignedNativeField432 N cutF center h U)
      f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))=
    chord (plaquetteGroup U F.1 (orderedFaceAxis F.2 0) (orderedFaceAxis F.2 1)):=by
  dsimp only
  unfold actualFirstRawSignedNativeField432
  rw [actualOldNativeGroupSourceFace432]
  let cut':Paper.Lattice(N*2):=Paper.fineSite center-1
  let UP:=actualNativeFieldToPaper (N*2) cutF U
  have hc:cut'+1=Paper.fineSite center:=by simp [cut']
  have hfield:actualFirstSignedMidPullFieldAt432 (N*2) h (cut'+1) UP=
      actualFirstSignedFinePullFieldAt432 N h center UP:=by
    rw [hc];rfl
  rw [←hfield,actualOldSignedPhysicalFaceChord432]
  have hlower:actualOldSignedPhysicalFaceLower432 cut' h (siteEquiv (N*2) cutF f.1)
        (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)=
      siteEquiv (N*2) cutF (actualFirstRawSignedFaceEquiv432 N cutF center h f).1:=by
    simp [actualOldSignedPhysicalFaceLower432,hc,
      actualFirstRawSignedFaceEquiv432,actualFirstRawSignedNativeFace432,
      actualOldSignedPhysicalFaceShift432,actualFirstSignedFineSiteAt432,actualFirstSignedMidSiteAt432] <;> abel
  rw [hlower]
  rcases actualOldSignedPlaneOrder432 h f.2 with ⟨hi,hj⟩|⟨hi,hj⟩
  · rw [show orderedFaceAxis (actualFirstRawSignedFaceEquiv432 N cutF center h f).2 0=
        h.1 (orderedFaceAxis f.2 0) from hi,
      show orderedFaceAxis (actualFirstRawSignedFaceEquiv432 N cutF center h f).2 1=
        h.1 (orderedFaceAxis f.2 1) from hj,
      ←actualOldNativeGroupSourceFace432,actualNativeFieldToPaper_reindex]
  · rw [show orderedFaceAxis (actualFirstRawSignedFaceEquiv432 N cutF center h f).2 0=
        h.1 (orderedFaceAxis f.2 1) from hi,
      show orderedFaceAxis (actualFirstRawSignedFaceEquiv432 N cutF center h f).2 1=
        h.1 (orderedFaceAxis f.2 0) from hj,
      actualOldPaperPlaquetteSwap432,actualOldPaperChordInverse432,
      ←actualOldNativeGroupSourceFace432,actualNativeFieldToPaper_reindex]

variable (M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)(cutF:Paper.Lattice(N*2))
local instance : NeZero M.val:=⟨M.ne_zero⟩
/-- The original oriented start is one of the four true lower
positive face corners, even for reverse signs and sorted axes.
Project that very vertex through the actual compound parent. -/
theorem actualFirstRawSignedAnchorIncident432 (center:Paper.Lattice N)(h:H)(f:RF):
    let F:=actualFirstRawSignedFaceEquiv432 N cutF center h f
    actualFirstRawSignedPhysicalOrientedAnchor432 N M L cutN cutF center h f∈
      firstFineIncident N M L cutN (siteEquiv (N*2) cutF F.1,
        orderedFaceAxis F.2 0,orderedFaceAxis F.2 1):=by
  dsimp only
  let e:=actualFirstRawSignedFaceEquiv432 N cutF center h f
  let x:=actualFirstSignedFineSiteAt432 N h center (siteEquiv (N*2) cutF f.1)
  let y:=siteEquiv (N*2) cutF e.1
  let i:=orderedFaceAxis f.2 0
  let j:=orderedFaceAxis f.2 1
  have hy:x=y+(if h.2 i then 0 else Paper.unitStep (h.1 i))+
      (if h.2 j then 0 else Paper.unitStep (h.1 j)):=by
    simp [x,y,e,i,j,actualFirstRawSignedFaceEquiv432,actualFirstRawSignedNativeFace432,
      actualOldSignedPhysicalFaceShift432] <;> abel
  change compoundNativeParent N M L cutN x∈
    firstFineIncident N M L cutN (y,orderedFaceAxis e.2 0,orderedFaceAxis e.2 1)
  rcases actualOldSignedPlaneOrder432 h f.2 with ⟨hi,hj⟩|⟨hi,hj⟩
  · have hi':orderedFaceAxis e.2 0=h.1 i:=hi
    have hj':orderedFaceAxis e.2 1=h.1 j:=hj
    rw [hi',hj',hy]
    by_cases h0:h.2 i <;> by_cases h1:h.2 j <;> simp [firstFineIncident,h0,h1]
  · have hi':orderedFaceAxis e.2 0=h.1 j:=hi
    have hj':orderedFaceAxis e.2 1=h.1 i:=hj
    rw [hi',hj',hy]
    by_cases h0:h.2 i <;> by_cases h1:h.2 j <;>
      simp [firstFineIncident,h0,h1,add_comm,add_left_comm,add_assoc]

variable {C K:Type}[Fintype C][Fintype K][DecidableEq C]
variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=RF)(B:=RegisteredBond M.val)(C:=C)(K:=K))
local notation "idH"=>actualFirstIdentityChannel432
include L cutN in
theorem actualFirstRegisteredRawSignedChord432
    (center:Paper.Lattice N)(h:H)
    (hF:∀h q,(X h).fx q=q.1 ∧ (X h).fμ q=orderedFaceAxis q.2 0 ∧
      (X h).fν q=orderedFaceAxis q.2 1)
    (hU:(X h).U=actualFirstRawSignedNativeField432 N cutF center h (X idH).U)
    (f:RF):
    chord ((X h).fineGroup f)=chord ((X idH).fineGroup (actualFirstRawSignedFaceEquiv432 N cutF center h f)):=by
  obtain ⟨hx,hi,hj⟩:=hF h f
  obtain ⟨hx0,hi0,hj0⟩:=hF idH (actualFirstRawSignedFaceEquiv432 N cutF center h f)
  unfold Input.fineGroup
  rw [hx,hi,hj,hx0,hi0,hj0,hU]
  exact actualFirstRawNativeFaceChord432 N cutF center h (X idH).U f

end
end Step17Source.Occupied.HardTwo
