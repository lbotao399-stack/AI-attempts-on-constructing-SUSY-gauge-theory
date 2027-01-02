import ActualOldNativeRawLikelihoodBound432
import ActualOldNativeRawReverseLikelihoodKeys432
import ActualOldNativeLocalH1OwnSite432
import OriginalActualGeneratedAncillaryQueryCounts851
import OriginalActualGeneratedOwnerData851
import OriginalActualRepairMarkComponents851

/-! Direct native likelihood field of the same current physical owner.
The old untracked numeric likelihood wrapper is not used. This is the
original GeneratedOwnerNumerics structure with its actual native key
factors, exact H1 location count, and original same-physical hInner,
hAnn, hReserve and ancillary inputs. SOURCE ONLY: original native
dependency closure is still incomplete, no fresh strict pass. -/
namespace U07ActualNativeOwnerNumerics
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualGeneratedOwnerData851 XuGap.ActualGeneratedAncillaryQueryCounts851
  XuGap.ActualSeedOwnerCardinality851 XuGap.NativeSchwartz XuGap.ActualInnerUnionReserve851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualSelectedEnergyRoster851
  XuGap.ActualEnergyOccurrence851 XuGap.ActualOwnerEnergyBinding851
  XuGap.ActualCompulsoryOwnerFinal851 XuGap.ActualOwnerEnergyExponential851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed:Type*}[Fintype Seed]

theorem native_likelihood_rep_bound (r:ℝ)(hr:1≤r)
    (l:ActualOldNativeReverseLikelihoodKey432 m)(x:NativeSite m)
    (hx:x∈actualOldNativeReverseLikelihoodAnchors432 l):
    dist l.1 x≤38*r := by
  rcases l with ⟨u,axis⟩
  cases axis with
  | none =>
    simp [actualOldNativeReverseLikelihoodAnchors432] at hx
    subst x
    simp
    linarith
  | some μ =>
    simp [actualOldNativeReverseLikelihoodAnchors432] at hx
    rcases hx with h|h
    · subst x
      simp
      linarith
    · subst x
      have hs:=ActualRepairMarkComponents851.storedStepDist (fromNativeSite u) μ
      have hsite:toNativeSite (fromNativeSite u)=u:=by
        funext i
        exact fromNativeSiteCoord _ i
      rw [hsite] at hs
      have h:dist u (toNativeSite (advance (fromNativeSite u) μ))≤1:=by
        change (nativeSupDist u (toNativeSite (advance (fromNativeSite u) μ)):ℝ)≤1
        exact_mod_cast hs
      exact h.trans (by linarith)

theorem native_likelihood_count
    (sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:1≤r)
    (o:originalFullSeedComponent851 sites r)(bRad Ninc:ℕ)(hb:500*r≤(bRad:ℝ))
    (hi:∀s,(sites s).card≤Ninc):
    (generatedLikelihoodRows sites r o actualOldNativeReverseLikelihoodAnchors432).card≤
      5*(Ninc*(2*bRad+1)^4*nativeOwnerCount sites r o) :=
  actualGeneratedTagCount sites r (by linarith) o bRad Ninc hb hi
    actualOldNativeReverseLikelihoodAnchors432 (native_likelihood_rep_bound r hr)

variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order]
 [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
 [Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G0:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
variable (U:Config n)(a:Site m→TagA)(b:Link m→TagB)

theorem native_likelihood_exp_bound (l:ActualOldNativeReverseLikelihoodKey432 m):
    0≤actualOldNativeRawReverseLikelihoodKey432 G0 U a b l ∧
    actualOldNativeRawReverseLikelihoodKey432 G0 U a b l≤
      Real.exp ((Fintype.card TagA:ℝ)+(Fintype.card TagB:ℝ)) := by
  have h:=actualOldNativeRawReverseLikelihoodBound432 G0 U a b (fromNativeSite l.1,l.2)
  have hA:0≤(Fintype.card TagA:ℝ):=by positivity
  have hB:0≤(Fintype.card TagB:ℝ):=by positivity
  have hs:max (Fintype.card TagA:ℝ) (Fintype.card TagB:ℝ)≤
      (Fintype.card TagA:ℝ)+(Fintype.card TagB:ℝ):=max_le
        (le_add_of_nonneg_right hB) (le_add_of_nonneg_left hA)
  have he:(Fintype.card TagA:ℝ)+(Fintype.card TagB:ℝ)≤
      Real.exp ((Fintype.card TagA:ℝ)+(Fintype.card TagB:ℝ)):=by
    linarith [Real.add_one_le_exp ((Fintype.card TagA:ℝ)+(Fintype.card TagB:ℝ))]
  exact ⟨h.1,h.2.trans (hs.trans he)⟩

variable {F B C K A H Fr De Pr:Type*}
 [Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Pr][DecidableEq C]

/-- Literal current native relative likelihood on the one actual held
field, and the original complete mandatory H1 roster. The other
arguments are the *same actual owner* numerical physical receipts
proved by the original local and annular source. -/
def actualNativeDirectGeneratedOwnerNumericsJan02
    (sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:1≤r)
    (o:originalFullSeedComponent851 sites r)(bRad Ninc:ℕ)(hb:500*r≤(bRad:ℝ))
    (hi:∀s,(sites s).card≤Ninc)
    (fine:H→F→NativeSite m)(noise:H→B→NativeSite m)
    (coarse:H→C→NativeSite m)(compl:H→K→NativeSite m)(affine:H→A→NativeSite m)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ)
    (frozen:Finset Fr)(fsite:Fr→NativeSite m)(sg:ℂ)
    (anchorsDe:De→Finset (NativeSite m))(anchorsPr:Pr→Finset (NativeSite m))
    (kindPr:Pr→OriginalShortMandatoryKind851)(detLog:De→ℂ)(profile:Pr→ℂ)
    (c t E Loss G P Bf Bd:ℝ)
    (hInner:∀h,E≤rawOwnedEnergy (actualInnerUnionMask sites r o)
      (fine h) (noise h) (coarse h) (compl h) (D h))
    (hAnn:(-Loss)≤∑h,(w h*rawOwnedEnergy
      (outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o))
      (fine h) (noise h) (coarse h) (compl h) (D h)+
      negativeAffine (outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o))
        (affine h) (selected h) (cur h)))
    (hReserve:c*t^2*(nativeOwnerCount sites r o:ℝ)≤E-Loss)
    (hG:0≤G)(hP:0≤P)(hsg:‖sg⁻¹‖≤Real.exp G)
    (hdet:∀d∈generatedDetRows sites r o anchorsDe,(detLog d).re≤P)
    (hfactor:∀l∈generatedProfileRows sites r o kindPr anchorsPr,‖profile l‖≤1)
    (hF:((generatedFrozenRows sites r o frozen fsite).card:ℝ)≤Bf*(nativeOwnerCount sites r o:ℝ))
    (hD:((generatedDetRows sites r o anchorsDe).card:ℝ)≤Bd*(nativeOwnerCount sites r o:ℝ))
    (hAbsorb:G*Bf+P*Bd+((Fintype.card TagA:ℝ)+(Fintype.card TagB:ℝ))*
        ((5*(Ninc*(2*bRad+1)^4):ℕ):ℝ)≤β.re*c*t^2/2):
    GeneratedOwnerNumerics sites r o fine noise coarse compl affine D w selected cur mean β
      frozen fsite sg anchorsDe actualOldNativeReverseLikelihoodAnchors432 anchorsPr kindPr detLog
      (actualOldNativeRawReverseLikelihoodKey432 G0 U a b) profile c t := by
  let H0:ℝ:=(Fintype.card TagA:ℝ)+(Fintype.card TagB:ℝ)
  let Bt:ℝ:=((5*(Ninc*(2*bRad+1)^4):ℕ):ℝ)
  have hT:((generatedLikelihoodRows sites r o actualOldNativeReverseLikelihoodAnchors432).card:ℝ)≤
      Bt*(nativeOwnerCount sites r o:ℝ):=by
    have he:=native_likelihood_count sites r hr o bRad Ninc hb hi
    unfold Bt
    exact_mod_cast (by simpa [Nat.mul_assoc] using he :
      (generatedLikelihoodRows sites r o actualOldNativeReverseLikelihoodAnchors432).card≤
        (5*(Ninc*(2*bRad+1)^4))*nativeOwnerCount sites r o)
  exact {E:=E,L:=Loss,G:=G,P:=P,H0:=H0,Bf:=Bf,Bd:=Bd,Bt:=Bt,
    hInner:=hInner,hAnn:=hAnn,hReserve:=hReserve,hG:=hG,hP:=hP,hH:=by unfold H0;positivity,
    hsg:=hsg,hdet:=hdet,hfactor:=hfactor,
    hl0:=fun l _=>(native_likelihood_exp_bound G0 U a b l).1,
    hl:=fun l _=>(native_likelihood_exp_bound G0 U a b l).2,
    hF:=hF,hD:=hD,hT:=hT,hAbsorb:=hAbsorb}

end
end U07ActualNativeOwnerNumerics
