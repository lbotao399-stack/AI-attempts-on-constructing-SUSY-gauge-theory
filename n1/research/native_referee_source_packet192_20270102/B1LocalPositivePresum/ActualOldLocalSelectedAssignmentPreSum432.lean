import ActualFullSelectedAssignmentPreSum432
namespace XuGap.ActualGeneratedComponentIntegrated851
open NativeSchwartz ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851
 ActualGeneratedMandatorySplit851 ActualWickPhysicalKey851 ActualWickGeneratedBase851
 ActualRecordPathAssignments851 ActualSeedOwnerCardinality851 ActualInnerUnionReserve851
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
variable {Y Seed F B C K A H Fr De Tag Pr γ ι κ χ Out SK:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
 [Fintype γ][Fintype ι][DecidableEq ι][Fintype κ][Fintype χ][LinearOrder Out][Fintype Out][Fintype SK]
variable {n:ℕ}{O:Fin n→Type}[∀i,Fintype (O i)]{PT:(i:Fin n)→SK→Type}[∀i j,Fintype (PT i j)]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (W:ActualWickValues (Z:=ι→ℝ) (Out:=Out) (O:=O) (PT:=PT))
local instance b1LocalOwnerDecEq:DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
variable (Owners:Finset (originalFullSeedComponent851 G.sites G.r))

def actualLocalAssignmentOwnerProduct432 (β:ℂ)(z:ι→ℝ):ℂ:=
  ∏owner∈Owners, (∏l∈originalFullMandatoryQueries851 G.sites G.r G.kind G.anchors owner,actualMandatoryValue G V β l z)*
    (∏l∈originalFullFrozenFor851 G.sites G.r G.frozen G.fsite owner,actualFrozenValue V l z)

def actualLocalSelectedAssignmentPayload432 (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(out:Finset Out)(d:ActualSelectedSlotAssignment432 W)(z:ι→ℝ):ℂ:=
  (actualLocalAssignmentOwnerProduct432 G V Owners β z*(∏g,ratio g z))*
    actualClippedWickAssignmentValue432 W (fun z=>∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2) z out d*score z

def actualLocalSelectedSignedPayload432 (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(out:Finset Out)(z:ι→ℝ):ℂ:=
  (actualLocalAssignmentOwnerProduct432 G V Owners β z*(∏g,ratio g z))*
    actualClippedWickValue {W with out:=out} (fun z=>∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2) z*score z

def actualLocalSelectedAssignmentLive432 (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:ι→ℝ):Prop:=
  ∃d:ActualSelectedSlotAssignment432 W,∃out:Finset Out,
    actualLocalSelectedAssignmentPayload432 G V W Owners β ratio score e R out d z≠0

def actualLocalSelectedAssignmentPreSum432 (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:ι→ℝ):ℝ:=
  ∑d:ActualSelectedSlotAssignment432 W,∑out:Finset Out,
    ‖actualLocalSelectedAssignmentPayload432 G V W Owners β ratio score e R out d z‖

local notation "cnt"=> (Fintype.card {s:Seed // originalFullSeedOwner851 G.sites G.r s∈Owners}:ℝ)
variable (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)(e:κ×χ↪ι)(R:ℝ)
local notation "Live"=>actualLocalSelectedAssignmentLive432 G V W Owners β ratio score e R
local notation "Pre"=>actualLocalSelectedAssignmentPreSum432 G V W Owners β ratio score e R
local notation "rare"=>fun z:ι→ℝ=>∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2

theorem actualLocalSelectedAssignmentSum432(out:Finset Out)(z:ι→ℝ):
    actualLocalSelectedSignedPayload432 G V W Owners β ratio score e R out z=
      ∑d:ActualSelectedSlotAssignment432 W,actualLocalSelectedAssignmentPayload432 G V W Owners β ratio score e R out d z:=by
  classical
  unfold actualLocalSelectedSignedPayload432 actualLocalSelectedAssignmentPayload432
  by_cases hz:rare z
  · simp only [actualClippedWickValue,actualClippedWickAssignmentValue432,if_pos hz,
      actualGeneratedBaseExact,Finset.mul_sum,Finset.sum_mul]
  · simp [actualClippedWickValue,actualClippedWickAssignmentValue432,hz]

theorem actualLocalAssignmentPreSumZero432(z:ι→ℝ)(hl:¬Live z):Pre z=0:=by
  classical
  unfold actualLocalSelectedAssignmentPreSum432
  apply Finset.sum_eq_zero
  intro d _
  apply Finset.sum_eq_zero
  intro out _
  apply norm_eq_zero.mpr
  by_contra h
  exact hl ⟨d,out,h⟩

theorem actualLocalAssignmentLiveRare432(z:ι→ℝ)(hl:Live z):rare z:=by
  classical
  by_contra hr
  obtain ⟨d,out,hd⟩:=hl
  apply hd
  simp [actualLocalSelectedAssignmentPayload432,actualClippedWickAssignmentValue432,hr]

theorem actualLocalSelectedAssignmentGuardedMagnitude432
    (c t lam packet:ℝ)(z:ι→ℝ)
    (hTilt:Live z→Real.exp (lam*packet)*‖actualLocalAssignmentOwnerProduct432 G V Owners β z‖≤
      Real.exp (-(β.re*c*t^2/2)*cnt))
    (F0:γ→ℝ)(hF0:∀g,0≤F0 g)(P0:ℝ)(hP0:0≤P0)
    (hratio:Live z→∀g,‖ratio g z‖≤F0 g)(hscore:Live z→‖score z‖≤P0)
    (wo:∀i,O i→ℝ)(wp:∀i j,PT i j→ℝ)(s b scalarCap:ℝ)
    (hh:0<W.h)(hb:0<b)(hs:0≤scalarCap)(hs0:0≤s)
    (ho:Live z→∀i p,‖W.openCoeff z i p‖≤wo i p)
    (hp:Live z→∀i j p,‖W.pairCoeff z i j p‖≤wp i j p)
    (hopen:Live z→∀i,∑p,wo i p≤s)(hpair:Live z→∀i,∑j,∑p,wp i j p≤b)
    (hscalar:Live z→‖W.scalar z‖≤scalarCap):
    Real.exp (lam*packet)*Pre z≤Real.exp (-(β.re*c*t^2/2)*cnt)*(∏g,F0 g)*
      (scalarCap*(s+2*(Real.sqrt b/W.h))^n)*P0:=by
  classical
  have hfprod:0≤∏g,F0 g:=Finset.prod_nonneg (fun g _=>hF0 g)
  by_cases live:Live z
  · have hown:=hTilt live
    have hrat:‖∏g,ratio g z‖≤∏g,F0 g:=by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun g _=>hratio live g)
    have hw0:=actualClippedWickAssignmentAllTargetsBound432 W rare z wo wp s b scalarCap hh hb hs hs0
      (ho live) (hp live) (hopen live) (hpair live) (hscalar live)
    have hsc:=hscore live
    unfold actualLocalSelectedAssignmentPreSum432 actualLocalSelectedAssignmentPayload432
    simp only [norm_mul]
    calc
      _=(Real.exp (lam*packet)*‖actualLocalAssignmentOwnerProduct432 G V Owners β z‖)*
        ‖∏g,ratio g z‖*(∑d:ActualSelectedSlotAssignment432 W,∑out:Finset Out,
          ‖actualClippedWickAssignmentValue432 W rare z out d‖)*‖score z‖:=by
        simp only [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        intro out _
        ring
      _≤_:=by gcongr
  · rw [actualLocalAssignmentPreSumZero432 G V W Owners β ratio score e R z live,mul_zero]
    positivity
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalSelectedAssignmentSum432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalAssignmentPreSumZero432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalAssignmentLiveRare432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalSelectedAssignmentGuardedMagnitude432
