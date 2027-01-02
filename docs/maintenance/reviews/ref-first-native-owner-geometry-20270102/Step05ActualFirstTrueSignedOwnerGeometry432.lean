import ActualFirstHardTwoOwnerInput432
import ActualPhysicalRowMatrixRegistration432
import ActualOldSignedPhysicalOrientedAnchor432
import ActualLemma11ReferenceComponentArrays432
import Step05ActualFirstAncillaryPhysicalAnchor432
import OriginalActualOwnerNativeAnchorAffineBind851

/-! Source candidate for the missing literal first signed owner constructor.
Keep oriented start anchors distinct from canonically stored positive faces.
This is not an elaboration receipt: the original signed-channel import chain
is incomplete in the public source roster. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualGeneratedComponentIntegrated851 XuGap.ActualOwnerNativeAnchorAffineBind851
  XuGap.NativeSchwartz
open scoped BigOperators

variable (N M : ℕ+) (L : ℕ)
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero (N*2).val := ⟨(N*2).ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val) := nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "X" => Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)

def actualFirstRawSignedPhysicalOrientedAnchor432
    (cutN : Paper.Lattice N) (cutF : Paper.Lattice (N*2))
    (center : Paper.Lattice N) (h : H) (p : F) : NativeSite M.val :=
  compoundNativeParent N M L cutN
    (actualFirstSignedFineSiteAt432 N h center (siteEquiv (N*2) cutF p.1))

def actualFirstSignedComplementAnchor432
    (cutN : Paper.Lattice N) (cutOut : Paper.Lattice M)
    (h : H) (k : K) : NativeSite M.val :=
  match k with
  | .inl p => compoundNativeParent N M L cutN
      (actualFirstSignedFineSiteAt432 N h (cutN+1)
        (Paper.fineSite (siteEquiv N cutN p.1)))
  | .inr p => actualOldSignedCoarseAnchor432 cutOut h p.1

variable {Pr : Type} [Fintype Pr]

def actualFirstSignedPhysicalOwnerGeometry432
    (cutF : Paper.Lattice (N*2)) (cutN : Paper.Lattice N)
    (cutOut : Paper.Lattice M) (X0 : H → X)
    (Sf : Finset F) (Sn : Finset B) (Bad : Finset (NativeSite M.val))
    (r : ℝ) (selF : H → F → Bool) (selB : H → B → Bool)
    (frozen : Finset (FineLink N))
    (anchorsPr : Pr → Finset (NativeSite M.val))
    (kindPr : Pr → OriginalShortMandatoryKind851) :
    ActualOwnerGeometry (Y:=NativeSite M.val)(Seed:=actualChosenSeeds Sf Sn Bad)
      (F:=F)(B:=B)(C:=C)(K:=K)(A:=InputRow F B)(H:=H)
      (Fr:=FineLink N)(De:=FineLink N)(Tag:=ActualReferenceTag M)(Pr:=Pr) where
  sites := firstGeneratedSeedSites N M L cutF cutN X0 actualFirstIdentityChannel432 id Sf Sn Bad
  r := r
  fine h := actualFirstRawSignedPhysicalOrientedAnchor432 N M L cutN cutF (cutN+1) h
  noise h b := actualOldSignedCoarseAnchor432 cutOut h b.1
  coarse h q := actualOldSignedCoarseAnchor432 cutOut h q.1
  compl := actualFirstSignedComplementAnchor432 N M L cutN cutOut
  affine h := physicalAffineAnchor
    (actualFirstRawSignedPhysicalOrientedAnchor432 N M L cutN cutF (cutN+1) h)
    (fun b => actualOldSignedCoarseAnchor432 cutOut h b.1)
  w := fun _ => 1/384
  selected h := physicalAffineSelected (selF h) (selB h)
  frozen := frozen
  fsite e := compoundNativeParent N M L cutN e.1
  anchorsDe := actualFirstDetAnchors432 N M L cutN
  anchorsTag := actualFirstTagAnchors432 M
  anchorsPr := anchorsPr
  kindPr := kindPr

theorem actualFirstChannelWeightSum432 (hc : Fintype.card H = 384) :
    (∑ _h : H, (1/384 : ℝ)) = 1 := by
  simp [hc]
  norm_num

end Step17Source.Occupied.HardTwo
