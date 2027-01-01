import ActualOldNativeAffectedComponentCount432
import ActualOldNativeInnerOwnerExactCore432

/-! Original typed chosen seed roster and exact generated incident sites
(§10.3). The native component witness is no longer arbitrary: if a
very-large input is a registered chosen seed, then any assigned affected
row has that witness in the SAME original 20r inner component. Exact
original profile support is used below to prove mandatory large seed
membership. Source registration of the chosen profile sector remains. -/
noncomputable section
set_option quotPrecheck false
namespace XuGap.ActualChosenSeedSector851
variable {F B Flag:Type}
def actualChosenSeeds (Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag):Finset (F⊕(B⊕Flag)):=
  Sf.disjSum (Sn.disjSum Bad)
end XuGap.ActualChosenSeedSector851

namespace XuGap.ActualGeneratedSeedGeometry851
open ActualPhysicalRowPriceBinding851 ActualFiniteSU2OverlapU01 ActualChosenSeedSector851
variable {n m:ℕ}[NeZero n][NeZero m]
variable {F B C K Flag:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq Flag]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
def generatedSeedSites (L:ℕ)(flag:Flag→NativeSite m)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (s:actualChosenSeeds Sf Sn Bad):Finset (NativeSite m):=
  Sum.elim (physicalFineIncident X L) (Sum.elim (physicalNoiseIncident X) (fun f=>{flag f})) s.val
end XuGap.ActualGeneratedSeedGeometry851

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset Flag)

def actualOldNativeInnerFineSeed432(p:(RegisteredFace N.val))(hp:p∈Sf):↥(actualChosenSeeds Sf Sn Bad):=
  ⟨.inl p,by simp [actualChosenSeeds,hp]⟩
def actualOldNativeInnerNoiseSeed432(p:(RegisteredBond M.val))(hp:p∈Sn):↥(actualChosenSeeds Sf Sn Bad):=
  ⟨.inr (.inl p),by simp [actualChosenSeeds,hp]⟩

variable (r:ℝ)
variable (A:ActualInnerComponent (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r)
def actualOldNativeInnerFineComponent432:Finset (RegisteredFace N.val):=by
  classical exact Sf.filter (fun p=>∃hp:p∈Sf,
    actualInnerOwner (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r (actualOldNativeInnerFineSeed432 Sf Sn Bad p hp)=A)
def actualOldNativeInnerNoiseComponent432:Finset (RegisteredBond M.val):=by
  classical exact Sn.filter (fun p=>∃hp:p∈Sn,
    actualInnerOwner (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r (actualOldNativeInnerNoiseSeed432 Sf Sn Bad p hp)=A)
def actualOldNativeInnerAssignedFaces432:Finset (RegisteredFace M.val):=by
  classical exact Finset.univ.filter (fun q=>actualInnerMask (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r A (toNativeSite q.1)=true)

/-- Exact original small profile support: if an unchosen key has
nonzero small profile χ((chord/a)^2), no chord above T≥2a is possible.
This is the original chosen-sector mandatory test, not a probability. -/
theorem actualOldNativeMandatoryVeryLarge432 (χ:ℝ→ℝ)(a T c:ℝ)(ha:0<a)(hT:2*a≤T)
    (hχ:∀z,4≤z→χ z=0)(hc:T<c):χ ((c/a)^2)=0:=by
  have h:2≤c/a:=(le_div_iff₀ ha).mpr (by linarith)
  exact hχ _ (by nlinarith)

theorem actualOldNativeAffectedInnerOwnerCount432(ρ T aF aN:ℝ)(χ:ℝ→ℝ)
    (hr:0≤r)(hρ:ρ≤r)(haF:0<aF)(haN:0<aN)(hTF:2*aF≤T)(hTN:2*aN≤T)
    (hχ:∀z,4≤z→χ z=0)
    (hFineSmall:∀p:(RegisteredFace N.val),p∉Sf→χ ((chord (((registeredOrdinaryInput S step row v U Ubar W Q cut)).fineGroup p)/aF)^2)≠0)
    (hNoiseSmall:∀p:(RegisteredBond M.val),p∉Sn→χ ((chord (((registeredOrdinaryInput S step row v U Ubar W Q cut)).noiseGroup p)/aN)^2)≠0):
    let assigned:=actualOldNativeInnerAssignedFaces432 S step row v U Ubar W Q cut flag Sf Sn Bad r A
    let fineComponent:=actualOldNativeInnerFineComponent432 S step row v U Ubar W Q cut flag Sf Sn Bad r A
    let noiseComponent:=actualOldNativeInnerNoiseComponent432 S step row v U Ubar W Q cut flag Sf Sn Bad r A
    (assigned\actualOldNativeCanonicalWeakFaceRoster432 S step row v U Ubar W Q cut ρ T).card≤
      24*(2*⌊ρ⌋₊+1)^4*(fineComponent∩actualOldNativeVeryLargeFine432 S step row v U Ubar W Q cut T).card+
      12*(2*⌊ρ⌋₊+1)^4*(noiseComponent∩actualOldNativeVeryLargeNoise432 S step row v U Ubar W Q cut T).card:=by
  classical
  dsimp only
  apply actualOldNativeAffectedComponentCount432
  intro q hq hneg
  have hAq:actualInnerMask (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r A (toNativeSite q.1)=true:=(Finset.mem_filter.mp hq).2
  unfold actualOldNativeUnaffectedAnchor432 at hneg
  rw [not_and_or,not_not,not_not] at hneg
  rcases hneg with ⟨p,hp,y,hy,hd⟩|⟨p,hp,y,hy,hd⟩
  · have hSf:p∈Sf:=by
      by_contra hn
      exact hFineSmall p hn (actualOldNativeMandatoryVeryLarge432 χ aF T _ haF hTF hχ hp)
    let s:=actualOldNativeInnerFineSeed432 Sf Sn Bad p hSf
    have hy':y∈(generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) s:=hy
    have hd':dist (toNativeSite q.1) y≤ρ:=hd
    have hOwn:=actualOldNativeAffectedSeedSameInner432 (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r ρ hr hρ A
      (toNativeSite q.1) hAq s y hy' hd'
    apply Or.inl
    exact ⟨p,Finset.mem_filter.mpr ⟨hSf,⟨hSf,hOwn⟩⟩,hp,y,hy,hd⟩
  · have hSn:p∈Sn:=by
      by_contra hn
      exact hNoiseSmall p hn (actualOldNativeMandatoryVeryLarge432 χ aN T _ haN hTN hχ hp)
    let s:=actualOldNativeInnerNoiseSeed432 Sf Sn Bad p hSn
    have hy':y∈(generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) s:=hy
    have hd':dist (toNativeSite q.1) y≤ρ:=hd
    have hOwn:=actualOldNativeAffectedSeedSameInner432 (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r ρ hr hρ A
      (toNativeSite q.1) hAq s y hy' hd'
    apply Or.inr
    exact ⟨p,Finset.mem_filter.mpr ⟨hSn,⟨hSn,hOwn⟩⟩,hp,y,hy,hd⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMandatoryVeryLarge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffectedInnerOwnerCount432
