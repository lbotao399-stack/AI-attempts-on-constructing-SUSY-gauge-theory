import ActualOldReverseLikelihoodOwnerRoster432
import ActualOldNativeRawReverseLikelihoodKeys432
import ActualOldNativeLocalH1OwnSite432
import ActualOldNativeHeldProfileRegistration432
import ActualOldIncomingRawFlagBadMeasurable432
import ActualOldOwnerProfileFactors432
import ActualOldNativeInstalledOwnerProfile432

/-! Direct original profile/likelihood source coimport. SOURCE ONLY:
the original duplicate native/old branch imports must be unified and
this file strictly replayed before a native receipt can be claimed. -/
namespace U07ActualLiveOwnerSeam
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualPhysicalRowPriceBinding851
  Step17Source.Occupied.HardTwo Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section

variable {m : ℕ} [NeZero m]

theorem old_native_likelihood_site (u : NativeSite m) :
    actualOldLikelihoodStoredSite432 u = fromNativeSite u := by
  have h := actualOldNativeLikelihoodPhysicalSiteFromNative432
    (actualOldLikelihoodStoredSite432 u)
  rw [actualOldLikelihoodStoredSite_toNative432] at h
  exact h.symm

theorem old_native_likelihood_anchor (l : ActualOldReverseLikelihoodKey432 m) :
    actualOldReverseLikelihoodAnchors432 l = actualOldNativeReverseLikelihoodAnchors432 l := by
  rcases l with ⟨u,i⟩
  cases i with
  | none => rfl
  | some a =>
    unfold actualOldReverseLikelihoodAnchors432 actualOldNativeReverseLikelihoodAnchors432
    rw [old_native_likelihood_site]

variable {n : ℕ} [NeZero n]
section Likelihood
variable {Patch Order TagA TagB Box Edge Face : Type}
 [Fintype Patch] [Fintype Order] [Nonempty Order]
 [Fintype TagA] [Nonempty TagA] [Fintype TagB] [Nonempty TagB]
 [Fintype Box] [Nonempty Box] [Fintype Edge] [Fintype Face]
variable {JN : ℕ}
variable (G : RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (U : Config n) (a : Site m→TagA) (b : Link m→TagB)

/-- One common geometry and its actual decoder, no different tag law. -/
theorem old_native_likelihood_value (l : ActualOldReverseLikelihoodKey432 m) :
    actualOldReverseLikelihoodValue432 JN (fun (_:Unit)=>rawSiteOK432 G)
      (fun (_:Unit)=>rawSiteEligible432 G) (fun (_:Unit)=>rawBondOK432 G)
      G.decode () U a b l =
    actualOldNativeRawReverseLikelihoodKey432 G U a b l := by
  classical
  rcases l with ⟨u,i⟩
  cases i with
  | none =>
    unfold actualOldReverseLikelihoodValue432 actualOldNativeRawReverseLikelihoodKey432
      actualOldNativeRawReverseLikelihood432
    rw [old_native_likelihood_site]
    unfold actualOldSiteRelativeLikelihood432 actualOldNativeRawSiteRelativeLikelihood432
      actualOldSiteBranchWeight432 actualOldNativeRawSiteBranchWeight432
    rfl
  | some k =>
    unfold actualOldReverseLikelihoodValue432 actualOldNativeRawReverseLikelihoodKey432
      actualOldNativeRawReverseLikelihood432
    rw [old_native_likelihood_site]
    unfold actualOldBondRelativeLikelihood432 actualOldNativeRawBondRelativeLikelihood432
      actualOldBondBranchWeight432 actualOldNativeRawBondBranchWeight432 rawBondWeight432
    rfl

end Likelihood

variable {F B C K : Type} [DecidableEq F] [DecidableEq B]
variable (X : Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

theorem old_native_profile_kind (p : ActualOldOwnerProfileKey432 F B n) :
    actualOldOwnerProfileKind432 p = actualOldNativeOwnerProfileKind432 p := by
  rcases p with p|p|p|p|p <;> rfl

theorem old_native_profile_value (χ ρ : ℝ→ℝ) (δ W cchart : ℝ)
    (Sf : Finset F) (Sn : Finset B) (covered bad : Site n→Bool)
    (active : Link n→Bool) (rlink : Link n→ℝ)
    (p : ActualOldOwnerProfileKey432 F B n) :
    actualOldOwnerProfileValue432 X χ ρ δ W cchart Sf Sn covered bad active rlink p =
      actualOldNativeOwnerProfileValue432 X χ ρ δ W cchart Sf Sn covered bad active rlink p := by
  rcases p with p|p|p|p|p <;> rfl

theorem old_native_profile_anchor (L : ℕ) (covered : Site n→Bool)
    (active : Link n→Bool) (p : ActualOldOwnerProfileKey432 F B n) :
    actualOldOwnerProfileAnchors432 X L covered active p =
      actualOldNativeOwnerProfileAnchors432 X L covered active p := by
  rcases p with p|p|p|p|p <;> rfl

variable {N : ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩

theorem old_native_incoming_flag (U : Config N.val) (t : ℝ) (x : Site N.val) :
    actualOldIncomingFlagBad432 U t x = actualOldNativeFineBad432 U t x := by
  classical
  rfl

end
end U07ActualLiveOwnerSeam
