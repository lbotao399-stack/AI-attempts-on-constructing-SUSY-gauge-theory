import Step05ActualFirstTrueSignedOwnerGeometry432
import Step05ActualFirstAnnularPhysicalRowCounts432
import ActualFirstSignedPhysicalStoredRead432
import ActualOldReverseHeldTaggedEnergyReceipt432
import OriginalActualOwnerDelayedTaylorAbsorption851
import ActualFirstAnnularPrimitive432

/-! Direct actual annular count on signed ORIENTED starts, not
canonically stored lower corners. Use the same original selected
geometry. Source candidate; standard native donor supplies scalar
delay after actual label fibre count. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeOwnerFineCount851
  XuGap.ActualOldReverseHeldTaggedPredictor432 XuGap.ActualSelectedEnergyRoster851
  XuGap.ActualCompulsoryOwnerFinal851 XuGap.ActualInnerUnionReserve851
  XuGap.ActualOwnerEnergyBinding851 XuGap.ActualSeedOwnerCardinality851
  XuGap.ActualFirstAnnularPrimitive432 XuGap.ActualWeightedAnnularNative851
  XuGap.ActualOwnerDelayedTaylorAbsorption851
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M

/-- This is an injective COUNTING label, not a new physical
face or a change to the original signed storage convention. -/
def actualFirstSignedOrientedFaceCountEmbedding432(h:H):F↪Face (N*2) where
  toFun p:=(actualFirstSignedFineSiteAt432 N h (cutN+1) (siteEquiv (N*2) cutF p.1),
    orderedFaceAxis p.2 0,orderedFaceAxis p.2 1)
  inj':=by
    intro p q hp
    have h0:=congrArg Prod.fst hp
    unfold actualFirstSignedFineSiteAt432 at h0
    have h1:=congrArg (fun x=>actualFirstSignedSiteInv432 h
      (x-Paper.fineSite (cutN+1))) h0
    have he: p.1=q.1:=
      (siteEquiv (N*2) cutF).injective (by
        simpa [actualFirstSignedSiteInv_left432] using h1)
    exact actualOldRegisteredFaceKeyInjective432 (N*2).val (by
      exact Prod.ext he (congrArg Prod.snd hp))

def actualFirstSignedOrientedNoiseCountEmbedding432(h:H):B↪NativeSite M.val×Fin 4 where
  toFun p:=(actualOldSignedCoarseAnchor432 cutOut h p.1,p.2)
  inj':=by
    intro p q hq
    have h0:=congrArg Prod.fst hq
    unfold actualOldSignedCoarseAnchor432 at h0
    have h1:actualOldSignedNativeOrientedStart432 cutOut h p.1=
        actualOldSignedNativeOrientedStart432 cutOut h q.1:=by
      apply siteCoordInjective
      intro j
      exact congrFun h0 j
    exact Prod.ext ((actualOldSignedNativeOrientedStartEquiv432 cutOut h).injective h1)
      (congrArg Prod.snd hq)

def actualFirstSignedOrientedCoarseCountEmbedding432(h:H):C↪NativeSite M.val×(Fin 4×Fin 4) where
  toFun p:=(actualOldSignedCoarseAnchor432 cutOut h p.1,orderedFaceAxis p.2 0,orderedFaceAxis p.2 1)
  inj':=by
    intro p q hq
    have h0:=congrArg Prod.fst hq
    unfold actualOldSignedCoarseAnchor432 at h0
    have h1:actualOldSignedNativeOrientedStart432 cutOut h p.1=
        actualOldSignedNativeOrientedStart432 cutOut h q.1:=by
      apply siteCoordInjective
      intro j
      exact congrFun h0 j
    exact actualOldRegisteredFaceKeyInjective432 M.val (by
      exact Prod.ext ((actualOldSignedNativeOrientedStartEquiv432 cutOut h).injective h1)
        (congrArg Prod.snd hq))

variable {Seed:Type}[Fintype Seed][DecidableEq Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(o:originalFullSeedComponent851 sites r)
local notation "outer" => outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o)
local notation "fine" => actualFirstRawSignedPhysicalOrientedAnchor432 N M L cutN cutF (cutN+1)
local notation "noise" => fun (h:H) (b:B)=>actualOldSignedCoarseAnchor432 cutOut h b.1
local notation "coarse" => fun (h:H) (q:C)=>actualOldSignedCoarseAnchor432 cutOut h q.1

theorem actualFirstSignedOrientedAnnularCounts432
    (hL:0<L)(hNM:N.val=L*M.val)(hr:0≤r)(b:ℕ)(hb:500*r≤(b:ℝ))
    (hi:∀s,(sites s).card≤4)(h:H):
    (rawOwned outer (fine h)).card≤(4*(2*b+1)^4*((2*L)^4*16))*nativeOwnerCount sites r o∧
    (rawOwned outer (noise h)).card≤(4*(2*b+1)^4*4)*nativeOwnerCount sites r o∧
    (rawOwned outer (coarse h)).card≤(4*(2*b+1)^4*16)*nativeOwnerCount sites r o:=by
  refine ⟨?_,?_,?_⟩
  · exact actualFirstAnnularFineLabelsCount432 N M L cutN sites r o
      (actualFirstSignedOrientedFaceCountEmbedding432 N cutF cutN h) hL hNM hr b hb hi
  · simpa using actualFirstAnnularOutputLabelsCount432 M sites r o
      (actualFirstSignedOrientedNoiseCountEmbedding432 M cutOut h) hr b hb hi
  · simpa [Fintype.card_prod] using actualFirstAnnularOutputLabelsCount432 M sites r o
      (actualFirstSignedOrientedCoarseCountEmbedding432 M cutOut h) hr b hb hi

variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (af:H→F→Fin 2→Fin 3→ℝ)(ab:H→B→Fin 3→ℝ)
local notation "w" => (fun _ : H=>(1/384:ℝ))
variable (ann:AnnularPrimitives X outer fine noise coarse af ab w)

theorem actualFirstDirectSignedAnnularPaid432
    (hL:0<L)(hNM:N.val=L*M.val)(hr:1≤r)(b:ℕ)(hb:500*r≤(b:ℝ))
    (hi:∀s,(sites s).card≤4)
    (t cdc0 tc0 c0 A0 E0 V0 M0 G0 tail Ccount:ℝ)
    (ht:0≤t)(hc0:0≤c0)(hcdc0:0≤cdc0)(htc0:0≤tc0)
    (hhcdc:∀h,(X h).cdc=cdc0)(hhtc:∀h,(X h).tc=tc0)
    (htail:0≤tail)(hA0:0≤A0)(hE0:0≤E0)(hV0:0≤V0)(hM0:0≤M0)(hG0:0≤G0)
    (hCount0:0≤Ccount)(hDm:0≤ann.Dm)(hDg:0≤ann.Dg)
    (hA':ann.A≤A0*t)(hE':ann.E≤E0*(r^2*t^2+tail))(hV':ann.V≤V0*t)
    (hM':ann.Dm≤M0*(r^2*t^2+tail))(hG':ann.Dg≤G0*(r*t+tail))(hTc:tc0≤2*t)
    (hCountF:((4*(2*b+1)^4*((2*L)^4*16):ℕ):ℝ)≤Ccount*r^4)
    (hCountB:((4*(2*b+1)^4*4:ℕ):ℝ)≤Ccount*r^4)
    (hCountC:((4*(2*b+1)^4*16:ℕ):ℝ)≤Ccount*r^4)
    (hAffine:9*A0*E0*Ccount*r^4*(r^2*t^2+tail)≤((c0/8)/16)*t)
    (hQuartic:2*cdc0*Ccount*r^4*t^2≤(c0/8)/16)
    (hMismatch:6*V0*M0*Ccount*r^4*(r^2*t^2+tail)≤((c0/8)/16)*t)
    (hDefect:3*V0^2*G0*Ccount*r^4*(r*t+tail)≤(c0/8)/16):
    generatedAnnularLoss X outer fine noise coarse af ab w ann≤
      c0/32*t^2*(nativeOwnerCount sites r o:ℝ):=by
  have hm:0≤(nativeOwnerCount sites r o:ℝ):=by positivity
  unfold generatedAnnularLoss
  calc
    _≤∑h:H,w h*(c0/32*t^2*(nativeOwnerCount sites r o:ℝ)):=by
      apply Finset.sum_le_sum
      intro h _
      have hcounts:=actualFirstSignedOrientedAnnularCounts432 N M L cutF cutN cutOut
        sites r o hL hNM (by linarith) b hb hi h
      have hF:((rawOwned outer (fine h)).card:ℝ)≤Ccount*r^4*(nativeOwnerCount sites r o:ℝ):=
        (by exact_mod_cast hcounts.1).trans (mul_le_mul_of_nonneg_right hCountF hm)
      have hB:((rawOwned outer (noise h)).card:ℝ)≤Ccount*r^4*(nativeOwnerCount sites r o:ℝ):=
        (by exact_mod_cast hcounts.2.1).trans (mul_le_mul_of_nonneg_right hCountB hm)
      have hC:((rawOwned outer (coarse h)).card:ℝ)≤Ccount*r^4*(nativeOwnerCount sites r o:ℝ):=
        (by exact_mod_cast hcounts.2.2).trans (mul_le_mul_of_nonneg_right hCountC hm)
      have hp:=actualAnnularDelayedReserve ann.A ann.E ann.V ann.Dm ann.Dg cdc0 tc0 t r
        A0 E0 V0 M0 G0 tail Ccount (c0/8) (nativeOwnerCount sites r o)
        (rawOwned outer (fine h)).card (rawOwned outer (noise h)).card
        (rawOwned outer (coarse h)).card ann.hA ann.hE ann.hV hDm hDg hcdc0
        ht htc0 (by linarith) htail hA0 hE0 hV0 hM0 hG0 hCount0
        hA' hE' hV' hM' hG' hTc hF hB hC hAffine hQuartic hMismatch hDefect
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold annularPhysicalLoss
      rw [hhcdc h,hhtc h]
      linarith only [hp]
    _=_:=by
      rw [←Finset.sum_mul,actualFirstSignedChannelWeightSumCore432,one_mul]

end Step17Source.Occupied.HardTwo

namespace Step17Source.Occupied.HardTwo
theorem actualFirstComputedOwnerMargin432(c0 μ t m Mag loss:ℝ)
    (hc:0≤c0)(hm:0≤m)(hLoss:loss≤c0/32*t^2*m):
    c0/16*t^2*m+μ/8*t*Mag≤c0/8*t^2*m+μ/8*t*Mag-loss:=by
  have h:0≤c0/32*t^2*m:=by positivity
  linarith
end Step17Source.Occupied.HardTwo
