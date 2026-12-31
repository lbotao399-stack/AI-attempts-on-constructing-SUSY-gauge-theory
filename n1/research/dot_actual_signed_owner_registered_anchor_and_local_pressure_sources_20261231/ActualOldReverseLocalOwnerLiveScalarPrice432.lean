import ActualOldReverseLocalOwnerScalarPrice432

/-! Direct old local Γ Eq12.9 on literal LIVE owner product.
Actual analytic numerical prerequisites only where complete
original mandatory/frozen B is nonzero. Failed/zero original
owner factor already has zero modulus; no fabricated energy
bound, no extra guard. Same Used, same selected owner roster. -/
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

theorem actualOldReverseLocalOwnerLiveScalarPrice432
    (hr:0≤G.r)(β:ℂ)(hβ:0<β.re)(c t:ℝ)(hw:∀h,0≤G.w h)(hsum:∑h,G.w h=1)
    (hNoInner:∀owner∈Owners,∀h p,actualInnerUnionMask G.sites G.r owner (G.affine h p)=true→G.selected h p=false)
    (hNum:∀owner∈Owners,∀z,
      actualOldReverseSelectedOwnerFactor432 G V β owner z≠0→
      GeneratedOwnerNumerics G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
        (V.rows z) G.w G.selected (V.cur z) (V.mean z) β
        G.frozen G.fsite (V.sg z) G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr
        (V.detLog z) (V.likelihood z) (V.profile z) c t)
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
    let ownerPrice:=fun owner:originalFullSeedComponent851 G.sites G.r=>
      Real.exp (-β.re*c*t^2*(nativeOwnerCount G.sites G.r owner:ℝ)/2)
    let B:=(∏owner∈Owners,ownerPrice owner)*B0
    let price:=ENNReal.ofReal B*
      (ENNReal.ofReal ((∏g,x g)^4*Real.exp ((8+16*Kc*Dc)*(∑g,x g))))^(1/4:ℝ)*
      (ENNReal.ofReal (Real.exp ((2*ac*Kc*(Fintype.card χ:ℝ)-ac*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
      (ENNReal.ofReal (Sc^2*((2*k).factorial:ℝ)*
        (4*(1+Kc)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ)
    let R0:ℝ:=(ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price).toReal
    Integrable (fun z=>‖f z‖*‖actualComplexDensity Q β z‖)∧
      (∫z,‖f z‖*‖actualComplexDensity Q β z‖)≤R0:=by
  classical
  intro f ownerPrice B price R0
  have howner:∀owner∈Owners,∀z,‖actualOldReverseSelectedOwnerFactor432 G V β owner z‖≤ownerPrice owner:=by
    intro owner ho z
    by_cases hl:actualOldReverseSelectedOwnerFactor432 G V β owner z=0
    · rw [hl,norm_zero]
      exact Real.exp_nonneg _
    · exact (hNum owner ho z hl).bound hr hβ.le hw hsum (hNoInner owner ho)
  have hB:0≤B:=mul_nonneg (Finset.prod_nonneg fun o _=>Real.exp_nonneg _) hB0
  have henv:∀z,ENNReal.ofReal ‖f z‖≤
    ENNReal.ofReal (B*(∏g,F0 g z)*P0 z)*
      ({z:ι→ℝ|∀j:κ,R^2≤∑a:χ,(z(e(j,a)))^2}.indicator (fun _=>1) z):=
    actualOldReverseLocalOwnerScalarEnvelope432 G V Owners β ratio base score
      ownerPrice F0 P0 B0 (fun _=>Real.exp_nonneg _) hF0 (fun z=>(hP z).1) hB0
      howner hratio hbase hscore e R hrare
  have hReal:(∫⁻ z,ENNReal.ofReal ‖f z‖ ∂originalGaussianMeasure944 (β.re•Q))≤price:=by
    apply (lintegral_mono henv).trans
    exact originalSelectedGaussianComponent944 C0 (β.re•Q) hK
      (originalPositiveCovarianceScale944 hQ hβ) hC hcap ha has e d x F0 hd hx hD hsmall hF0 hmF
      hFbound k P0 (fun _=>B) hS hmP hP hB (fun _=>⟨hB,le_rfl⟩)
  have hfinite:price≠⊤:=by
    unfold price
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) ?_) ?_
    all_goals exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hL:(∫⁻ z,ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z*f z‖)≤
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price:=by
    rw [originalSelectedSignedL1_851 Q hQ β hβ f hf]
    exact mul_le_mul_right hReal _
  have hI:=originalSelectedSignedIntegrable851 Q hQ β hβ f hf price hfinite hReal
  have hnorm:∀z:ι→ℝ,‖MagneticGrid.originalJoinedDensity944 Q β z*f z‖=
      ‖f z‖*‖actualComplexDensity Q β z‖:=by
    intro z
    rw [norm_mul,mul_comm]
    rfl
  have hInt:Integrable (fun z=>‖f z‖*‖actualComplexDensity Q β z‖):=by
    have hn:=hI.norm
    simp_rw [hnorm] at hn
    exact hn
  have hfin:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite
  refine ⟨hInt,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun z=>mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      hInt.aestronglyMeasurable]
  simp_rw [hnorm] at hL
  exact ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin hL) hfin hL

end
end XuGap.ActualGeneratedComponentIntegrated851
