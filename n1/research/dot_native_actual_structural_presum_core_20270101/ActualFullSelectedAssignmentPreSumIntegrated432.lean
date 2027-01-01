import ActualFullSelectedAssignmentPreSum432
import OriginalActualFullSelectedFlagReserveIntegrated851

/-! Integrate the positive absolute literal assignment pre-sum, not the
already-cancelled signed output, against the SAME actual selected joint
Gaussian. Original mandatory owner reserve and physical ratio/rare/score
bounds are used on structural assignment support only. No second
normalizer, no factorization of dependent Gaussian coordinates, no
continuum/fitted-history claim. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851
 ActualWickPhysicalKey851 ActualWickGeneratedBase851 ActualRecordPathAssignments851
 ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
 ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped BigOperators ENNReal
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr Out SK:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
 [LinearOrder Out][Fintype Out][Fintype SK]
variable {n:ℕ}{O:Fin n→Type}[∀i,Fintype (O i)]{PT:(i:Fin n)→SK→Type}[∀i j,Fintype (PT i j)]
local instance (sites:Seed→Finset Y)(r:ℝ):DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
variable {γ ι κ χ:Type}[Fintype γ][Fintype ι][DecidableEq ι][Fintype κ][Fintype χ]
variable (G1:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V1:ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (W1:ActualWickValues (Z:=ι→ℝ) (Out:=Out) (O:=O) (PT:=PT))

/-- Literal same physical Gaussian pre-sum and magnitude tilt, one
nonnegative finite all-assignment root. -/
def actualSelectedAssignmentTilt432 (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R lam:ℝ)(packet:(ι→ℝ)→ℝ)(z:ι→ℝ):ℂ:=
  ((Real.exp (lam*packet z)*actualSelectedAssignmentPreSum432 G1 V1 W1 β ratio score e R z:ℝ):ℂ)

theorem actualSelectedAssignmentTiltNorm432 (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R lam:ℝ)(packet:(ι→ℝ)→ℝ)(z:ι→ℝ):
    ‖actualSelectedAssignmentTilt432 G1 V1 W1 β ratio score e R lam packet z‖=
      Real.exp (lam*packet z)*actualSelectedAssignmentPreSum432 G1 V1 W1 β ratio score e R z:=by
  unfold actualSelectedAssignmentTilt432 actualSelectedAssignmentPreSum432
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  positivity

/-- Each actual physical density multiplies each actual assignment;
finite absolute sum equals density times the positive pre-sum, without
moving norm through any signed sum. -/
theorem actualSelectedAssignmentDensitySum432 (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R lam:ℝ)(packet:(ι→ℝ)→ℝ)(z:ι→ℝ)(density:ℂ):
    (∑d:ActualSelectedSlotAssignment432 W1,∑out:Finset Out,
      ENNReal.ofReal ‖density*((Real.exp (lam*packet z):ℂ)*
        actualGeneratedSelectedAssignmentPayload432 G1 V1 W1 β ratio score e R out d z)‖)=
      ENNReal.ofReal ‖density*actualSelectedAssignmentTilt432 G1 V1 W1 β ratio score e R lam packet z‖:=by
  classical
  -- Reassociate the inner all-output sums before using the outer finite sum.
  have hInner(d:ActualSelectedSlotAssignment432 W1):
      (∑out:Finset Out,ENNReal.ofReal ‖density*((Real.exp (lam*packet z):ℂ)*
        actualGeneratedSelectedAssignmentPayload432 G1 V1 W1 β ratio score e R out d z)‖)=
      ENNReal.ofReal (∑out:Finset Out,‖density*((Real.exp (lam*packet z):ℂ)*
        actualGeneratedSelectedAssignmentPayload432 G1 V1 W1 β ratio score e R out d z)‖):=by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  -- Use the explicit inner identity; no extra number of assignments or output subsets.
  simp_rw [hInner]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>norm_nonneg _))]
  congr 1
  simp only [norm_mul,actualSelectedAssignmentTiltNorm432,actualSelectedAssignmentPreSum432,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  simp only [Finset.mul_sum,mul_assoc]

/-- Actual original selected Gaussian, stronger structural-live suppliers
on true complete pre-assignment support, and termwise absolute integral. -/
theorem actualFullSelectedAssignmentGuardedMagnitudeIntegrated432
    (hr:0≤G1.r)(hdiam:∀l x,x∈G1.anchors l→∀y,y∈G1.anchors l→dist x y≤8*G1.r)
    (hfrozen:∀l∈G1.frozen,∃s,G1.fsite l∈originalFullSeedHalo851 G1.sites G1.r s)
    (ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (F0:γ→(ι→ℝ)→ℝ)(P0:(ι→ℝ)→ℝ)(hF0:∀g z,0≤F0 g z)
    (e:κ×χ↪ι)(R:ℝ)(Q C0:Matrix ι ι ℝ)(hQ:Q.PosDef)(β:ℂ)(hβ:0<β.re)
    (hratio:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→∀g,‖ratio g z‖≤F0 g z)
    (hscore:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→‖score z‖≤P0 z)
    (c t μ lam:ℝ)(ht:0<t)(hμ:0≤μ)(hlam:0≤lam)(hLamBound:lam≤β.re*μ*t/2)
    (packet:(ι→ℝ)→ℝ)(hmPacket:Measurable packet)
    (M:(ι→ℝ)→ originalFullSeedComponent851 G1.sites G1.r→ℝ)(hM:∀z owner,0≤M z owner)
    (hN:∀owner,0<nativeOwnerCount G1.sites G1.r owner)
    (hPacket:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→
      packet z≤∑owner∈Finset.univ.image (originalFullSeedOwner851 G1.sites G1.r),M z owner)
    (hw:∀h,0≤G1.w h)(hsum:∑h,G1.w h=1)
    (hNoInner:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→
      ∀owner h p,actualInnerUnionMask G1.sites G1.r owner (G1.affine h p)=true→G1.selected h p=false)
    (hOwnerNumerics:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→
      ∀owner:originalFullSeedComponent851 G1.sites G1.r,GeneratedOwnerNumerics G1.sites G1.r owner
        G1.fine G1.noise G1.coarse G1.compl G1.affine (V1.rows z) G1.w G1.selected
        (V1.cur z) (V1.mean z) β G1.frozen G1.fsite (V1.sg z) G1.anchorsDe G1.anchorsTag
        G1.anchorsPr G1.kindPr (V1.detLog z) (V1.likelihood z) (V1.profile z) c t)
    (hMag:∀z,∀live:actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z,∀owner,
      c*t^2*(nativeOwnerCount G1.sites G1.r owner:ℝ)+μ*t*M z owner≤
        (hOwnerNumerics z live owner).E-(hOwnerNumerics z live owner).L)
    (wo:(ι→ℝ)→∀i,O i→ℝ)(wp:(ι→ℝ)→∀i j,PT i j→ℝ)(s b scalarCap:ℝ)
    (hh:0<W1.h)(hb:0<b)(hs:0≤scalarCap)(hs0:0≤s)
    (ho:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→∀i p,‖W1.openCoeff z i p‖≤wo z i p)
    (hp:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→∀i j p,‖W1.pairCoeff z i j p‖≤wp z i j p)
    (hopen:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→∀i,∑p,wo z i p≤s)
    (hpair:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→∀i,∑j,∑p,wp z i j p≤b)
    (hscalar:∀z,actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z→‖W1.scalar z‖≤scalarCap)
    {Kc Dc ac S:ℝ}(hK:0<Kc)(hC:(β.re • Q)*C0=1)
    (hcap:(Kc • (1:Matrix ι ι ℝ)-C0).PosSemidef)(ha:0≤ac)(has:2*ac≤1/(2*Kc))
    (d:γ→ι→ℝ)(x:γ→ℝ)(hd:∀g i,0≤d g i)(hx:∀g,0≤x g)
    (hD:∀g,∑i,d g i≤Dc)(hsmall:∀i,16*(∑g,d g i*x g)≤1/(2*Kc))
    (hmF:∀g,Measurable (F0 g))(hFbound:∀g z,F0 g z≤x g*Real.exp (2*x g*(1+∑i,d g i*(z i)^2)))
    (k:ℕ)(hS:0≤S)(hmP:Measurable P0)(hP:∀z,0≤P0 z ∧ P0 z≤S*(1+∑i,(z i)^2)^k)
    (hf:∀(a:ActualSelectedSlotAssignment432 W1)(out:Finset Out),
      Measurable (actualGeneratedSelectedAssignmentPayload432 G1 V1 W1 β ratio score e R out a)):
    let f:=actualSelectedAssignmentTilt432 G1 V1 W1 β ratio score e R lam packet
    let B:=Real.exp (-(β.re*c*t^2/2)*(Fintype.card Seed:ℝ))*
      (scalarCap*(s+2*(Real.sqrt b/W1.h))^n)
    let price:=ENNReal.ofReal B*
        (ENNReal.ofReal ((∏g,x g)^4*Real.exp ((8+16*Kc*Dc)*(∑g,x g))))^(1/4:ℝ)*
        (ENNReal.ofReal (Real.exp ((2*ac*Kc*(Fintype.card χ:ℝ)-ac*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
        (ENNReal.ofReal (S^2*((2*k).factorial:ℝ)*
          (4*(1+Kc)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ)
    (∫⁻z,∑a:ActualSelectedSlotAssignment432 W1,∑out:Finset Out,
      ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z*
        ((Real.exp (lam*packet z):ℂ)*actualGeneratedSelectedAssignmentPayload432 G1 V1 W1 β ratio score e R out a z)‖)≤
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price ∧
      Integrable (fun z=>MagneticGrid.originalJoinedDensity944 Q β z*f z):=by
  classical
  intro f B price
  have hmTilt:Measurable (fun z:ι→ℝ=>Real.exp (lam*packet z)):=by fun_prop
  have hmSum:Measurable (actualSelectedAssignmentPreSum432 G1 V1 W1 β ratio score e R):=by
    unfold actualSelectedAssignmentPreSum432
    exact Finset.measurable_sum _ (fun a _=>Finset.measurable_sum _ (fun out _=>(hf a out).norm))
  have hfm:Measurable f:=Complex.continuous_ofReal.measurable.comp (hmTilt.mul hmSum)
  have hnorm:∀z,‖f z‖=Real.exp (lam*packet z)*actualSelectedAssignmentPreSum432 G1 V1 W1 β ratio score e R z:=
    actualSelectedAssignmentTiltNorm432 G1 V1 W1 β ratio score e R lam packet
  have hB:0≤B:=by dsimp [B]; positivity
  have he:∀z,ENNReal.ofReal ‖f z‖≤
      ENNReal.ofReal (B*(∏g,F0 g z)*P0 z)*
      ({z:ι→ℝ|∀j:κ,R^2≤∑c:χ,(z (e (j,c)))^2}.indicator (fun _=>1) z):=by
    intro z
    by_cases hz:∀j:κ,R^2≤∑c:χ,(z (e (j,c)))^2
    · rw [Set.indicator_of_mem (show z∈{z:ι→ℝ|∀j:κ,R^2≤∑c:χ,(z (e (j,c)))^2} from hz),mul_one]
      apply ENNReal.ofReal_le_ofReal
      have h:=actualFullSelectedAssignmentGuardedMagnitudeReserve432 G1 V1 W1 hr hdiam hfrozen β hβ.le
        c t μ lam (packet z) ht hμ hlam hLamBound (M z) (hM z) hN hw hsum
        z ratio score e R (hNoInner z) (hPacket z) (hOwnerNumerics z) (hMag z)
        (fun g=>F0 g z) (fun g=>hF0 g z) (P0 z) (hP z).1
        (hratio z) (hscore z) (wo z) (wp z) s b scalarCap hh hb hs hs0 (ho z) (hp z) (hopen z) (hpair z) (hscalar z)
      rw [hnorm z]
      exact h.trans_eq (by dsimp [B]; ring)
    · have hnd:¬actualSelectedAssignmentLive432 G1 V1 W1 β ratio score e R z:=
        fun live=>hz (actualAssignmentLiveRare432 G1 V1 W1 β ratio score e R z live)
      rw [hnorm z,actualAssignmentPreSumZero432 G1 V1 W1 β ratio score e R z hnd,mul_zero]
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
  · simp_rw [actualSelectedAssignmentDensitySum432 G1 V1 W1 β ratio score e R lam packet]
    rw [originalSelectedSignedL1_851 Q hQ β hβ f hfm]
    exact mul_le_mul_right hReal _
  · exact originalSelectedSignedIntegrable851 Q hQ β hβ f hfm price hfinite hReal

end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualSelectedAssignmentDensitySum432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualFullSelectedAssignmentGuardedMagnitudeIntegrated432
