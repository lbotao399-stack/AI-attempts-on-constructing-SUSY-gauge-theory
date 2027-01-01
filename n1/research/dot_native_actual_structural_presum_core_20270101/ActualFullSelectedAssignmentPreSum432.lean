import OriginalActualGeneratedComponentIntegrated851
import OriginalActualFinitePayloadAllTargetsBound851
import OriginalActualFullMandatoryMagnitudeReserve851

/-! Original complete selected component, on the SAME owner geometry G1,
values V1, Wick W1, selected ratio/score and rare mask as the original
signed coefficient. Enumerate actual literal SlotChoice assignments
before any final exterior cancellation. The owner numerical/inner-mask
suppliers are used ONLY on actual nonzero assignment support, not on
final signed-vector support. No new coefficient oracle, path roster or
normalized Gaussian. Quantitative native root still requires actual
physical hNum/hMag and row prices. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open NativeSchwartz ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851
 ActualGeneratedMandatorySplit851 ActualWickPhysicalKey851 ActualWickGeneratedBase851
 ActualRecordPathAssignments851 ActualSeedOwnerCardinality851 ActualInnerUnionReserve851
open scoped BigOperators
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr γ ι κ χ Out SK:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
 [Fintype γ][Fintype ι][DecidableEq ι][Fintype κ][Fintype χ][LinearOrder Out][Fintype Out][Fintype SK]
variable {n:ℕ}{O:Fin n→Type}[∀i,Fintype (O i)]{PT:(i:Fin n)→SK→Type}[∀i j,Fintype (PT i j)]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (W:ActualWickValues (Z:=ι→ℝ) (Out:=Out) (O:=O) (PT:=PT))

abbrev ActualSelectedSlotAssignment432 {Z:Type}
    (W0:ActualWickValues (Z:=Z) (Out:=Out) (O:=O) (PT:=PT)):=
  ∀i,SlotChoice (O:=O) (P:=fun i j=>PT i (W0.key j)) i

/-- One actual signed ordered matching term, not its final signed sum.
The rare guard and scalar use the identical W1. -/
def actualClippedWickAssignmentValue432 {Z:Type}
    (W0:ActualWickValues (Z:=Z) (Out:=Out) (O:=O) (PT:=PT))
    (rare:Z→Prop)(z:Z)(out:Finset Out)(d:ActualSelectedSlotAssignment432 W0):ℂ:=by
  classical
  exact if rare z then W0.scalar z*generatedActualPayload (W0.openCoeff z)
    (fun i j=>W0.pairCoeff z i (W0.key j)) W0.target W0.h out d else 0

def actualGeneratedSelectedAssignmentPayload432 (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)
    (score:(ι→ℝ)→ℂ)(e:κ×χ↪ι)(R:ℝ)(out:Finset Out)
    (d:ActualSelectedSlotAssignment432 W)(z:ι→ℝ):ℂ:=
  originalFullSelectedActualPayload851 G.sites G.r G.kind G.anchors
    (actualMandatoryValue G V β) G.frozen (actualFrozenValue V) ratio
    (fun x=>actualClippedWickAssignmentValue432 W
      (fun z=>∀j:κ,R^2≤∑c:χ,(z (e (j,c)))^2) x out d) score z

/-- Whole-physical structural support, before final exterior cancellation. -/
def actualSelectedAssignmentLive432 (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:ι→ℝ):Prop:=
  ∃d:ActualSelectedSlotAssignment432 W,∃out:Finset Out,
    actualGeneratedSelectedAssignmentPayload432 G V W β ratio score e R out d z≠0

def actualSelectedAssignmentPreSum432 (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:ι→ℝ):ℝ:=
  ∑d:ActualSelectedSlotAssignment432 W,∑out:Finset Out,
    ‖actualGeneratedSelectedAssignmentPayload432 G V W β ratio score e R out d z‖

/-- Exact unchanged original final coefficient as the sum of literal
complete assignment payloads. This is not a factorized Wick law. -/
theorem actualGeneratedSelectedAssignmentSum432 (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(out:Finset Out)(z:ι→ℝ):
    actualGeneratedSelectedPayload G V {W with out:=out} β ratio score e R z=
      ∑d:ActualSelectedSlotAssignment432 W,actualGeneratedSelectedAssignmentPayload432 G V W β ratio score e R out d z:=by
  classical
  unfold actualGeneratedSelectedPayload actualGeneratedSelectedAssignmentPayload432
  unfold originalFullSelectedActualPayload851
  by_cases hz:∀j:κ,R^2≤∑c:χ,(z (e (j,c)))^2
  · simp only [actualClippedWickValue,actualClippedWickAssignmentValue432,if_pos hz,
      actualGeneratedBaseExact,Finset.mul_sum,Finset.sum_mul]
  · simp [actualClippedWickValue,actualClippedWickAssignmentValue432,hz]

/-- A signed output nonzero implies structural live, but the reverse
is not assumed: distinct matching terms may cancel. -/
theorem actualSignedLiveImpliesAssignment432 (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:ι→ℝ)
    (hlive:∃out:Finset Out,actualGeneratedSelectedPayload G V {W with out:=out} β ratio score e R z≠0):
    actualSelectedAssignmentLive432 G V W β ratio score e R z:=by
  classical
  rcases hlive with ⟨out,hout⟩
  by_contra hn
  apply hout
  rw [actualGeneratedSelectedAssignmentSum432 G V W β ratio score e R out z]
  exact Finset.sum_eq_zero (fun d _=>by
    by_contra hd
    exact hn ⟨d,out,hd⟩)

/-- Structural live implies the exact original compulsory owner product
is nonzero. This supplies the literal mandatory guard used by (11.5),
not a new independent physical selector. -/
theorem actualAssignmentLiveMandatoryProduct432 (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:ι→ℝ)
    (hlive:actualSelectedAssignmentLive432 G V W β ratio score e R z):
    (∏l∈originalFullMandatoryAll851 G.sites G.r G.kind G.anchors,actualMandatoryValue G V β l z)*
      (∏l∈G.frozen,actualFrozenValue V l z)≠0:=by
  classical
  rcases hlive with ⟨d,out,hd⟩
  intro hz
  apply hd
  simp [actualGeneratedSelectedAssignmentPayload432,originalFullSelectedActualPayload851,hz]

/-- The final signed coefficient L1 really is bounded by the complete
pre-assignment envelope, by finite triangle only (not equality). -/
theorem actualSignedOutputL1LePreSum432 (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:ι→ℝ):
    (∑out:Finset Out,‖actualGeneratedSelectedPayload G V {W with out:=out} β ratio score e R z‖)≤
      actualSelectedAssignmentPreSum432 G V W β ratio score e R z:=by
  classical
  unfold actualSelectedAssignmentPreSum432
  calc
    _≤∑out:Finset Out,∑d:ActualSelectedSlotAssignment432 W,
      ‖actualGeneratedSelectedAssignmentPayload432 G V W β ratio score e R out d z‖:=by
        apply Finset.sum_le_sum
        intro out _
        rw [actualGeneratedSelectedAssignmentSum432 G V W β ratio score e R out z]
        exact norm_sum_le _ _
    _=_:=Finset.sum_comm

theorem actualAssignmentLiveRare432 (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:ι→ℝ)
    (hlive:actualSelectedAssignmentLive432 G V W β ratio score e R z):
    ∀j:κ,R^2≤∑c:χ,(z (e (j,c)))^2:=by
  classical
  rcases hlive with ⟨d,out,hd⟩
  by_contra hz
  apply hd
  simp [actualGeneratedSelectedAssignmentPayload432,originalFullSelectedActualPayload851,
    actualClippedWickAssignmentValue432,hz]

theorem actualAssignmentPreSumZero432 (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:ι→ℝ)
    (hlive:¬actualSelectedAssignmentLive432 G V W β ratio score e R z):
    actualSelectedAssignmentPreSum432 G V W β ratio score e R z=0:=by
  classical
  unfold actualSelectedAssignmentPreSum432
  apply Finset.sum_eq_zero
  intro d _
  apply Finset.sum_eq_zero
  intro out _
  have h:actualGeneratedSelectedAssignmentPayload432 G V W β ratio score e R out d z=0:=by
    by_contra hn
    exact hlive ⟨d,out,hn⟩
  rw [h,norm_zero]

/-- Same actual path-row cap, now summing ALL assignments and targets
before taking cancellations. Unique compatible Wick record gives no
extraneous number of targets. -/
theorem actualClippedWickAssignmentAllTargetsBound432 {Z:Type}
    (W0:ActualWickValues (Z:=Z) (Out:=Out) (O:=O) (PT:=PT))
    (rare:Z→Prop)(z:Z)(wo:∀i,O i→ℝ)(wp:∀i j,PT i j→ℝ)
    (s b scalarCap:ℝ)(hh:0<W0.h)(hb:0<b)(hs:0≤scalarCap)(hS:0≤s)
    (ho:∀i p,‖W0.openCoeff z i p‖≤wo i p)(hp:∀i j p,‖W0.pairCoeff z i j p‖≤wp i j p)
    (hopen:∀i,∑p,wo i p≤s)(hpair:∀i,∑j,∑p,wp i j p≤b)
    (hscalar:‖W0.scalar z‖≤scalarCap):
    (∑d:ActualSelectedSlotAssignment432 W0,∑out:Finset Out,
      ‖actualClippedWickAssignmentValue432 W0 rare z out d‖)
      ≤scalarCap*(s+2*(Real.sqrt b/W0.h))^n:=by
  classical
  by_cases he:rare z
  · simp only [actualClippedWickAssignmentValue432,if_pos he,norm_mul]
    have hBound:=actualOriginalFinitePayloadAllTargetsBound (W0.openCoeff z)
      (fun i j=>W0.pairCoeff z i (W0.key j)) W0.target wo
      (fun i j=>wp i (W0.key j)) W0.h b s hh hb ho (fun i j p=>hp i (W0.key j) p) hopen
      (fun i=>(actualFullTargetRestrictedSum W0.key wp
        (fun i j p=>(norm_nonneg _).trans (hp i j p)) i).trans (hpair i))
    calc
      _=‖W0.scalar z‖*(∑d:ActualSelectedSlotAssignment432 W0,∑out:Finset Out,
        ‖generatedActualPayload (W0.openCoeff z)
          (fun i j=>W0.pairCoeff z i (W0.key j)) W0.target W0.h out d‖):=by
        simp only [Finset.mul_sum]
      _≤_:=mul_le_mul hscalar hBound
        (Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>norm_nonneg _))) hs
  · simp [actualClippedWickAssignmentValue432,he]
    positivity

/-- Actual guarded owner reserve paying the TERM-WISE pre-sum. The
physical no-inner and E-L supplies are required on structural support;
no inference of a physical guard from final exterior cancellation. -/
theorem actualFullSelectedAssignmentGuardedMagnitudeReserve432
    (hr:0≤G.r)(hdia:∀l x,x∈G.anchors l→∀y,y∈G.anchors l→dist x y≤8*G.r)
    (hfroz:∀l∈G.frozen,∃s,G.fsite l∈originalFullSeedHalo851 G.sites G.r s)
    (β:ℂ)(hβ:0≤β.re)(c t μ lam packet:ℝ)(ht:0<t)(hμ:0≤μ)
    (hlam:0≤lam)(hLamBound:lam≤β.re*μ*t/2)
    (M:originalFullSeedComponent851 G.sites G.r→ℝ)(hM:∀owner,0≤M owner)
    (hN:∀owner,0<nativeOwnerCount G.sites G.r owner)
    (hw:∀h,0≤G.w h)(hsum:∑h,G.w h=1)
    (z:ι→ℝ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)(e:κ×χ↪ι)(R:ℝ)
    (hNoInner:actualSelectedAssignmentLive432 G V W β ratio score e R z→
      ∀owner h p,actualInnerUnionMask G.sites G.r owner (G.affine h p)=true→G.selected h p=false)
    (hPacket:actualSelectedAssignmentLive432 G V W β ratio score e R z→
      letI:=Classical.decEq (originalFullSeedComponent851 G.sites G.r)
      packet≤∑ owner∈Finset.univ.image (originalFullSeedOwner851 G.sites G.r),M owner)
    (hNum:actualSelectedAssignmentLive432 G V W β ratio score e R z→∀owner,GeneratedOwnerNumerics G.sites G.r owner
      G.fine G.noise G.coarse G.compl G.affine (V.rows z) G.w G.selected (V.cur z) (V.mean z)
      β G.frozen G.fsite (V.sg z) G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr
      (V.detLog z) (V.likelihood z) (V.profile z) c t)
    (hMag:∀live:actualSelectedAssignmentLive432 G V W β ratio score e R z,∀owner,
      c*t^2*(nativeOwnerCount G.sites G.r owner:ℝ)+μ*t*M owner≤
        (hNum live owner).E-(hNum live owner).L)
    (F0:γ→ℝ)(hF0:∀g,0≤F0 g)(P0:ℝ)(hP0:0≤P0)
    (hratio:actualSelectedAssignmentLive432 G V W β ratio score e R z→∀g,‖ratio g z‖≤F0 g)
    (hscore:actualSelectedAssignmentLive432 G V W β ratio score e R z→‖score z‖≤P0)
    (wo:∀i,O i→ℝ)(wp:∀i j,PT i j→ℝ)(s b scalarCap:ℝ)
    (hh:0<W.h)(hb:0<b)(hs:0≤scalarCap)(hs0:0≤s)
    (ho:actualSelectedAssignmentLive432 G V W β ratio score e R z→∀i p,‖W.openCoeff z i p‖≤wo i p)
    (hp:actualSelectedAssignmentLive432 G V W β ratio score e R z→∀i j p,‖W.pairCoeff z i j p‖≤wp i j p)
    (hopen:actualSelectedAssignmentLive432 G V W β ratio score e R z→∀i,∑p,wo i p≤s)
    (hpair:actualSelectedAssignmentLive432 G V W β ratio score e R z→∀i,∑j,∑p,wp i j p≤b)
    (hscalar:actualSelectedAssignmentLive432 G V W β ratio score e R z→‖W.scalar z‖≤scalarCap):
    Real.exp (lam*packet)*actualSelectedAssignmentPreSum432 G V W β ratio score e R z≤
      Real.exp (-(β.re*c*t^2/2)*(Fintype.card Seed:ℝ))*(∏g,F0 g)*
        (scalarCap*(s+2*(Real.sqrt b/W.h))^n)*P0:=by
  classical
  have hfprod:0≤∏g,F0 g:=Finset.prod_nonneg (fun g _=>hF0 g)
  by_cases live:actualSelectedAssignmentLive432 G V W β ratio score e R z
  · have hown:=actualFullMandatoryMagnitudeReserve G V hr β hβ c t μ lam packet ht hμ hlam hLamBound
      M hM hN (hPacket live) hw hsum (hNoInner live) z (hNum live) (hMag live)
    have hown':Real.exp (lam*packet)*
      ‖(∏l∈originalFullMandatoryAll851 G.sites G.r G.kind G.anchors,actualMandatoryValue G V β l z)*
         (∏l∈G.frozen,actualFrozenValue V l z)‖≤
      Real.exp (-(β.re*c*t^2/2)*(Fintype.card Seed:ℝ)):=by
      rw [←originalFullMandatoryGeneratorProduct851 G.sites G.r hr G.kind G.anchors hdia
          (fun l=>actualMandatoryValue G V β l z),
          ←originalFullFrozenGeneratorProduct851 G.sites G.r G.frozen G.fsite hfroz (fun l=>actualFrozenValue V l z),
          ←Finset.prod_mul_distrib]
      exact hown
    have hrat:‖∏g,ratio g z‖≤∏g,F0 g:=by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun g _=>hratio live g)
    let rare:=fun z:ι→ℝ=>∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2
    have hw0:=actualClippedWickAssignmentAllTargetsBound432 W rare z wo wp s b scalarCap hh hb hs hs0
      (ho live) (hp live) (hopen live) (hpair live) (hscalar live)
    have hsc:=hscore live
    unfold actualSelectedAssignmentPreSum432 actualGeneratedSelectedAssignmentPayload432 originalFullSelectedActualPayload851
    simp only [norm_mul]
    calc
      _=(Real.exp (lam*packet)*‖(∏l∈originalFullMandatoryAll851 G.sites G.r G.kind G.anchors,
        actualMandatoryValue G V β l z)*(∏l∈G.frozen,actualFrozenValue V l z)‖)*
        ‖∏g,ratio g z‖*(∑d:ActualSelectedSlotAssignment432 W,∑out:Finset Out,
          ‖actualClippedWickAssignmentValue432 W rare z out d‖)*‖score z‖:=by
        simp only [norm_mul,Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        intro out _
        dsimp [rare]
        ring
      _≤_:=by gcongr
  · rw [actualAssignmentPreSumZero432 G V W β ratio score e R z live,mul_zero]
    positivity

end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualGeneratedSelectedAssignmentSum432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualSignedLiveImpliesAssignment432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualAssignmentLiveMandatoryProduct432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualSignedOutputL1LePreSum432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualAssignmentLiveRare432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualAssignmentPreSumZero432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualClippedWickAssignmentAllTargetsBound432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualFullSelectedAssignmentGuardedMagnitudeReserve432
