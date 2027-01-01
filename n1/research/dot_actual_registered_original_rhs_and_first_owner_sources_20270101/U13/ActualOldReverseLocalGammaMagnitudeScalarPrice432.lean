import ActualOldReverseLocalOwnerScalarWeight432
import ActualOldSelectedSeedCount432

/-! Direct actual selected GLOBAL owner local scalar Eq12.9 with original fixed held physical packet magnitude tilt (ESTIMATE ONLY). hTilt is exactly actualOldReverseHeldTaggedGammaMagnitudeTotal432, not another physical weight.
same used Gaussian receiver. No fictitious empty seed law
or global all-owner product. Each actual selected per-owner
numerical theorem supplies its own fixed price; only the
actual selected owner subset is multiplied. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 NativeSchwartz
  ActualSelectedEnergyRoster851 ActualSeedOwnerCardinality851
  ActualInnerUnionReserve851 MeasureTheory
open Step17Source.Occupied.HardTwo
open scoped BigOperators ENNReal Matrix
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr γ ι κ χ:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C][DecidableEq Fr]
 [Fintype γ][Fintype ι][DecidableEq ι][Fintype κ][Fintype χ]
variable (G:ActualOwnerGeometry (Y:=Y)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr))
local instance : DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
variable (Owners:Finset (originalFullSeedComponent851 G.sites G.r))

theorem actualOldReverseLocalGammaMagnitudeScalarPrice432
    (β:ℂ)(hβ:0<β.re)(c t:ℝ)
    (λ packet:ℝ)
    (hTilt:∀z,Real.exp (λ*packet)*
      ‖∏owner∈Owners,actualOldReverseSelectedOwnerFactor432 G V β owner z‖≤
        Real.exp (-(β.re*c*t^2/2)*(Fintype.card (ActualOldLocalSelectedSeed432 G.sites G.r Owners):ℝ)))
    (ratio:γ→(ι→ℝ)→ℂ)(base score:(ι→ℝ)→ℂ)
    (F0:γ→(ι→ℝ)→ℝ)(P0:(ι→ℝ)→ℝ)(B0:ℝ)
    (hF0:∀g z,0≤F0 g z)(hB0:0≤B0)
    (hratio:∀g z,‖ratio g z‖≤F0 g z)(hbase:∀z,‖base z‖≤B0)
    (hscore:∀z,‖score z‖≤P0 z)
    (e:κ×χ↪ι)(R:ℝ)
    (hrare:∀z,¬(∀j:κ,R^2≤∑a:χ,(z (e (j,a)))^2)→base z=0)
    (Q C0:Matrix ι ι ℝ)(hQ:Q.PosDef)
    {Kc Dc ac Sc:ℝ}(hK:0<Kc)(hC:(β.re • Q)*C0=1)
    (hcap:(Kc • (1:Matrix ι ι ℝ)-C0).PosSemidef)
    (ha:0≤ac)(has:2*ac≤1/(2*Kc))
    (d:γ→ι→ℝ)(x:γ→ℝ)(hd:∀g i,0≤d g i)(hx:∀g,0≤x g)
    (hD:∀g,∑i,d g i≤Dc)(hsmall:∀i,16*(∑g,d g i*x g)≤1/(2*Kc))
    (hmF:∀g,Measurable (F0 g))
    (hFbound:∀g z,F0 g z≤x g*Real.exp (2*x g*(1+∑i,d g i*(z i)^2)))
    (k:ℕ)(hS:0≤Sc)(hmP:Measurable P0)
    (hP:∀z,0≤P0 z∧P0 z≤Sc*(1+∑i,(z i)^2)^k)
    (hf:Measurable (actualOldReverseLocalOwnerScalarWeight432 G V Owners β ratio base score)):
    let f:=actualOldReverseLocalOwnerScalarWeight432 G V Owners β ratio base score
    let B:=Real.exp (-(β.re*c*t^2/2)*
      (Fintype.card (ActualOldLocalSelectedSeed432 G.sites G.r Owners):ℝ))*B0
    let price:=ENNReal.ofReal B*
      (ENNReal.ofReal ((∏g,x g)^4*Real.exp ((8+16*Kc*Dc)*(∑g,x g))))^(1/4:ℝ)*
      (ENNReal.ofReal (Real.exp ((2*ac*Kc*(Fintype.card χ:ℝ)-ac*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
      (ENNReal.ofReal (Sc^2*((2*k).factorial:ℝ)*
        (4*(1+Kc)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ)
    let R0:ℝ:=(ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price).toReal
    Integrable (fun z=>‖f z‖*‖actualComplexDensity Q β z‖)∧
      Real.exp (λ*packet)*(∫z,‖f z‖*‖actualComplexDensity Q β z‖)≤R0:=by
  classical
  intro f B price R0
  let tilt:ℝ:=Real.exp (λ*packet)
  let fT:(ι→ℝ)→ℂ:=fun z=>(tilt:ℂ)*f z
  have htilt:0<tilt:=Real.exp_pos _
  have hfT:Measurable fT:=measurable_const.mul hf
  have hB:0≤B:=mul_nonneg (Real.exp_nonneg _) hB0
  have henv:∀z,ENNReal.ofReal ‖fT z‖≤
    ENNReal.ofReal (B*(∏g,F0 g z)*P0 z)*
      ({z:ι→ℝ|∀j:κ,R^2≤∑a:χ,(z(e(j,a)))^2}.indicator (fun _=>1) z):=by
    intro z
    by_cases hz:∀j:κ,R^2≤∑a:χ,(z(e(j,a)))^2
    · have hr:‖∏g,ratio g z‖≤∏g,F0 g z:=by
        rw [norm_prod]
        exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun g _=>hratio g z)
      have hR0:0≤∏g,F0 g z:=Finset.prod_nonneg (fun _ _=>hF0 _ _)
      rw [Set.indicator_of_mem (show z∈{z:ι→ℝ|∀j:κ,R^2≤∑a:χ,(z(e(j,a)))^2} from hz),mul_one]
      apply ENNReal.ofReal_le_ofReal
      unfold fT f actualOldReverseLocalOwnerScalarWeight432
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos htilt]
      have ht0:0≤Real.exp (-(β.re*c*t^2/2)*
        (Fintype.card (ActualOldLocalSelectedSeed432 G.sites G.r Owners):ℝ)):=Real.exp_nonneg _
      calc
        _=(tilt*‖∏owner∈Owners,actualOldReverseSelectedOwnerFactor432 G V β owner z‖)*
            ‖∏g,ratio g z‖*‖base z‖*‖score z‖:=by ring
        _≤B*(∏g,F0 g z)*P0 z:=by
          dsimp [B]
          have h1:=mul_le_mul (hTilt z) hr (norm_nonneg _) ht0
          have h2:=mul_le_mul h1 (hbase z) (norm_nonneg _) (mul_nonneg ht0 hR0)
          have h3:=mul_le_mul h2 (hscore z) (norm_nonneg _) (mul_nonneg (mul_nonneg ht0 hR0) hB0)
          simpa [tilt,mul_assoc,mul_left_comm,mul_comm] using h3
    · simp [fT,f,actualOldReverseLocalOwnerScalarWeight432,hrare z hz,hz]
  have hReal:(∫⁻ z,ENNReal.ofReal ‖fT z‖ ∂originalGaussianMeasure944 (β.re•Q))≤price:=by
    apply (lintegral_mono henv).trans
    exact originalSelectedGaussianComponent944 C0 (β.re•Q) hK
      (originalPositiveCovarianceScale944 hQ hβ) hC hcap ha has e d x F0 hd hx hD hsmall hF0 hmF
      hFbound k P0 (fun _=>B) hS hmP hP hB (fun _=>⟨hB,le_rfl⟩)
  have hfinite:price≠⊤:=by
    unfold price
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) ?_) ?_
    all_goals exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hL:(∫⁻ z,ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z*fT z‖)≤
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price:=by
    rw [originalSelectedSignedL1_851 Q hQ β hβ fT hfT]
    exact mul_le_mul_right hReal _
  have hI:=originalSelectedSignedIntegrable851 Q hQ β hβ fT hfT price hfinite hReal
  have hnorm:∀z:ι→ℝ,‖MagneticGrid.originalJoinedDensity944 Q β z*fT z‖=
      tilt*(‖f z‖*‖actualComplexDensity Q β z‖):=by
    intro z
    unfold fT
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos htilt]
    -- actualJoinedDensity944 is this same normalized complex density.
    change ‖actualComplexDensity Q β z‖*(tilt*‖f z‖)=_
    ring
  have hIntTilt:Integrable (fun z=>tilt*(‖f z‖*‖actualComplexDensity Q β z‖)):=by
    have hn:=hI.norm
    simp_rw [hnorm] at hn
    exact hn
  have hInt:Integrable (fun z=>‖f z‖*‖actualComplexDensity Q β z‖):=by
    have hn:=hIntTilt.const_mul tilt⁻¹
    simpa [←mul_assoc,inv_mul_cancel₀ htilt.ne',one_mul] using hn
  have hfin:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite
  refine ⟨hInt,?_⟩
  change tilt*(∫z,‖f z‖*‖actualComplexDensity Q β z‖)≤R0
  rw [←integral_const_mul]
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun z=>mul_nonneg htilt.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
      hIntTilt.aestronglyMeasurable]
  simp_rw [hnorm] at hL
  exact ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin hL) hfin hL

end
end XuGap.ActualGeneratedComponentIntegrated851
