import ActualOldLocalSelectedAssignmentPreSum432
import ActualFullSelectedAssignmentPreSumIntegrated432
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851
 ActualWickPhysicalKey851 ActualWickGeneratedBase851 ActualRecordPathAssignments851
 ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
 ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
variable {Y Seed F B C K A H Fr De Tag Pr Out SK:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
 [LinearOrder Out][Fintype Out][Fintype SK]
variable {n:ℕ}{O:Fin n→Type}[∀i,Fintype (O i)]{PT:(i:Fin n)→SK→Type}[∀i j,Fintype (PT i j)]
variable {γ ι κ χ:Type}[Fintype γ][Fintype ι][DecidableEq ι][Fintype κ][Fintype χ]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (W:ActualWickValues (Z:=ι→ℝ) (Out:=Out) (O:=O) (PT:=PT))
local instance b1LocalIntegralOwnerDecEq:DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
variable (Owners:Finset (originalFullSeedComponent851 G.sites G.r))
variable (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)(e:κ×χ↪ι)(R:ℝ)
local notation "cnt"=> (Fintype.card {s:Seed // originalFullSeedOwner851 G.sites G.r s∈Owners}:ℝ)
local notation "Live"=>actualLocalSelectedAssignmentLive432 G V W Owners β ratio score e R
local notation "Pre"=>actualLocalSelectedAssignmentPreSum432 G V W Owners β ratio score e R
local notation "Payload"=>actualLocalSelectedAssignmentPayload432 G V W Owners β ratio score e R

def actualLocalSelectedAssignmentTilt432(lam:ℝ)(packet:(ι→ℝ)→ℝ)(z:ι→ℝ):ℂ:=
  ((Real.exp (lam*packet z)*Pre z:ℝ):ℂ)

theorem actualLocalSelectedAssignmentTiltNorm432(lam:ℝ)(packet:(ι→ℝ)→ℝ)(z:ι→ℝ):
    ‖actualLocalSelectedAssignmentTilt432 G V W Owners β ratio score e R lam packet z‖=
      Real.exp (lam*packet z)*Pre z:=by
  unfold actualLocalSelectedAssignmentTilt432 actualLocalSelectedAssignmentPreSum432
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  positivity

theorem actualLocalSelectedAssignmentDensitySum432(lam:ℝ)(packet:(ι→ℝ)→ℝ)(z:ι→ℝ)(density:ℂ):
    (∑d:ActualSelectedSlotAssignment432 W,∑out:Finset Out,
      ENNReal.ofReal ‖density*((Real.exp (lam*packet z):ℂ)*Payload out d z)‖)=
      ENNReal.ofReal ‖density*actualLocalSelectedAssignmentTilt432 G V W Owners β ratio score e R lam packet z‖:=by
  classical
  have hInner(d:ActualSelectedSlotAssignment432 W):
      (∑out:Finset Out,ENNReal.ofReal ‖density*((Real.exp (lam*packet z):ℂ)*Payload out d z)‖)=
      ENNReal.ofReal (∑out:Finset Out,‖density*((Real.exp (lam*packet z):ℂ)*Payload out d z)‖):=by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  simp_rw [hInner]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>norm_nonneg _))]
  congr 1
  simp only [norm_mul,actualLocalSelectedAssignmentTiltNorm432,actualLocalSelectedAssignmentPreSum432,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  simp only [Finset.mul_sum,mul_assoc]

theorem actualLocalSelectedAssignmentGuardedMagnitudeIntegrated432
    (hβ:0<β.re)(Q C0:Matrix ι ι ℝ)(hQ:Q.PosDef)
    (c t lam:ℝ)(packet:(ι→ℝ)→ℝ)(hmPacket:Measurable packet)
    (hTilt:∀z,Live z→Real.exp (lam*packet z)*‖actualLocalAssignmentOwnerProduct432 G V Owners β z‖≤
      Real.exp (-(β.re*c*t^2/2)*cnt))
    (F0:γ→(ι→ℝ)→ℝ)(P0:(ι→ℝ)→ℝ)(hF0:∀g z,0≤F0 g z)
    (hratio:∀z,Live z→∀g,‖ratio g z‖≤F0 g z)(hscore:∀z,Live z→‖score z‖≤P0 z)
    (wo:(ι→ℝ)→∀i,O i→ℝ)(wp:(ι→ℝ)→∀i j,PT i j→ℝ)(s b scalarCap:ℝ)
    (hh:0<W.h)(hb:0<b)(hs:0≤scalarCap)(hs0:0≤s)
    (ho:∀z,Live z→∀i p,‖W.openCoeff z i p‖≤wo z i p)
    (hp:∀z,Live z→∀i j p,‖W.pairCoeff z i j p‖≤wp z i j p)
    (hopen:∀z,Live z→∀i,∑p,wo z i p≤s)(hpair:∀z,Live z→∀i,∑j,∑p,wp z i j p≤b)
    (hscalar:∀z,Live z→‖W.scalar z‖≤scalarCap)
    {Kc Dc ac S:ℝ}(hK:0<Kc)(hC:(β.re • Q)*C0=1)
    (hcap:(Kc • (1:Matrix ι ι ℝ)-C0).PosSemidef)(ha:0≤ac)(has:2*ac≤1/(2*Kc))
    (d:γ→ι→ℝ)(x:γ→ℝ)(hd:∀g i,0≤d g i)(hx:∀g,0≤x g)
    (hD:∀g,∑i,d g i≤Dc)(hsmall:∀i,16*(∑g,d g i*x g)≤1/(2*Kc))
    (hmF:∀g,Measurable (F0 g))(hFbound:∀g z,F0 g z≤x g*Real.exp (2*x g*(1+∑i,d g i*(z i)^2)))
    (k:ℕ)(hS:0≤S)(hmP:Measurable P0)(hP:∀z,0≤P0 z ∧ P0 z≤S*(1+∑i,(z i)^2)^k)
    (hf:∀(a:ActualSelectedSlotAssignment432 W)(out:Finset Out),Measurable (Payload out a)):
    let f:=actualLocalSelectedAssignmentTilt432 G V W Owners β ratio score e R lam packet
    let B:=Real.exp (-(β.re*c*t^2/2)*cnt)*(scalarCap*(s+2*(Real.sqrt b/W.h))^n)
    let price:=ENNReal.ofReal B*
        (ENNReal.ofReal ((∏g,x g)^4*Real.exp ((8+16*Kc*Dc)*(∑g,x g))))^(1/4:ℝ)*
        (ENNReal.ofReal (Real.exp ((2*ac*Kc*(Fintype.card χ:ℝ)-ac*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
        (ENNReal.ofReal (S^2*((2*k).factorial:ℝ)*
          (4*(1+Kc)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ)
    (∫⁻z,∑a:ActualSelectedSlotAssignment432 W,∑out:Finset Out,
      ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z*
        ((Real.exp (lam*packet z):ℂ)*Payload out a z)‖)≤
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price ∧
      Integrable (fun z=>MagneticGrid.originalJoinedDensity944 Q β z*f z):=by
  classical
  intro f B price
  have hmTilt:Measurable (fun z:ι→ℝ=>Real.exp (lam*packet z)):=by fun_prop
  have hmSum:Measurable Pre:=by
    unfold actualLocalSelectedAssignmentPreSum432
    exact Finset.measurable_sum _ (fun a _=>Finset.measurable_sum _ (fun out _=>(hf a out).norm))
  have hfm:Measurable f:=Complex.continuous_ofReal.measurable.comp (hmTilt.mul hmSum)
  have hnorm:∀z,‖f z‖=Real.exp (lam*packet z)*Pre z:=
    actualLocalSelectedAssignmentTiltNorm432 G V W Owners β ratio score e R lam packet
  have hB:0≤B:=by dsimp [B]; positivity
  have he:∀z,ENNReal.ofReal ‖f z‖≤
      ENNReal.ofReal (B*(∏g,F0 g z)*P0 z)*
      ({z:ι→ℝ|∀j:κ,R^2≤∑c:χ,(z (e (j,c)))^2}.indicator (fun _=>1) z):=by
    intro z
    by_cases hz:∀j:κ,R^2≤∑c:χ,(z (e (j,c)))^2
    · rw [Set.indicator_of_mem (show z∈{z:ι→ℝ|∀j:κ,R^2≤∑c:χ,(z (e (j,c)))^2} from hz),mul_one]
      apply ENNReal.ofReal_le_ofReal
      have h:=actualLocalSelectedAssignmentGuardedMagnitude432 G V W Owners β ratio score e R
        c t lam (packet z) z (hTilt z) (fun g=>F0 g z) (fun g=>hF0 g z) (P0 z) (hP z).1
        (hratio z) (hscore z) (wo z) (wp z) s b scalarCap hh hb hs hs0 (ho z) (hp z) (hopen z) (hpair z) (hscalar z)
      rw [hnorm z]
      exact h.trans_eq (by dsimp [B]; ring)
    · have hnd:¬Live z:=fun live=>hz (actualLocalAssignmentLiveRare432 G V W Owners β ratio score e R z live)
      rw [hnorm z,actualLocalAssignmentPreSumZero432 G V W Owners β ratio score e R z hnd,mul_zero]
      simp [hz]
  have hReal:(∫⁻z,ENNReal.ofReal ‖f z‖ ∂originalGaussianMeasure944 (β.re • Q))≤price:=by
    apply (lintegral_mono he).trans
    exact originalSelectedGaussianComponent944 C0 (β.re • Q) hK
      (originalPositiveCovarianceScale944 hQ hβ) hC hcap ha has e d x F0 hd hx hD hsmall hF0 hmF
      hFbound k P0 (fun _=>B) hS hmP hP hB (fun _=>⟨hB,le_rfl⟩)
  have hfinite:price≠⊤:=by
    unfold price
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) ?_) ?_
    all_goals exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  constructor
  · simp_rw [actualLocalSelectedAssignmentDensitySum432 G V W Owners β ratio score e R lam packet]
    rw [originalSelectedSignedL1_851 Q hQ β hβ f hfm]
    exact mul_le_mul_right hReal _
  · exact originalSelectedSignedIntegrable851 Q hQ β hβ f hfm price hfinite hReal
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalSelectedAssignmentTiltNorm432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalSelectedAssignmentDensitySum432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalSelectedAssignmentGuardedMagnitudeIntegrated432
