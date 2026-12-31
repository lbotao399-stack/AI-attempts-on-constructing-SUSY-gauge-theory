import ActualOldReverseLocalOwnerLiveScalarPrice432

/-! Original selected Γ scalar price on ONE actual provenance
branch event. The common numerical Weight is unchanged.
Only its positive scalar density is restricted for this
branch's proof: event is the actual support of the already
multiplied inherited rare representative. Joint distinct
physical rare events enter existing Eq12.9 once.
No independent draw or second χrare amplitude. Source-only. -/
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

variable (live:(ι→ℝ)→Prop)[DecidablePred live]

def actualOldProvenanceBranchBase432(base:(ι→ℝ)→ℂ)(z:ι→ℝ):ℂ:=
  if live z then base z else 0

theorem actualOldProvenanceBranchWeightEq432(β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)
    (base score:(ι→ℝ)→ℂ)(z:ι→ℝ):
    actualOldReverseLocalOwnerScalarWeight432 G V Owners β ratio
      (actualOldProvenanceBranchBase432 live base) score z=
      if live z then actualOldReverseLocalOwnerScalarWeight432 G V Owners β ratio base score z else 0:=by
  by_cases hz:live z<;>simp [actualOldProvenanceBranchBase432,actualOldReverseLocalOwnerScalarWeight432,hz]

theorem actualOldProvenanceBranchScalarEq12p9Price432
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
    (hrare:∀z,live z→base z≠0→∀j:κ,R^2≤∑a:χ,(z (e (j,a)))^2)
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
    (hf:Measurable (actualOldReverseLocalOwnerScalarWeight432 G V Owners β ratio base score))
    (hmLive:MeasurableSet {z:ι→ℝ|live z}):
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
    Integrable (fun z=>if live z then ‖f z‖*‖actualComplexDensity Q β z‖ else 0)∧
      (∫z,if live z then ‖f z‖*‖actualComplexDensity Q β z‖ else 0)≤R0:=by
  classical
  intro f ownerPrice B price R0
  let b0:=actualOldProvenanceBranchBase432 live base
  have hb0:∀z,‖b0 z‖≤B0:=by
    intro z
    by_cases hz:live z <;> simp [b0,actualOldProvenanceBranchBase432,hz,hbase,hB0]
  have he:∀z,¬(∀j:κ,R^2≤∑a:χ,(z (e (j,a)))^2)→b0 z=0:=by
    intro z hn
    by_cases hl:live z
    · by_contra hb
      have hbn:base z≠0:=by simpa [b0,actualOldProvenanceBranchBase432,hl] using hb
      exact hn (hrare z hl hbn)
    · simp [b0,actualOldProvenanceBranchBase432,hl]
  have hm:Measurable (actualOldReverseLocalOwnerScalarWeight432 G V Owners β ratio b0 score):=by
    have hEq:actualOldReverseLocalOwnerScalarWeight432 G V Owners β ratio b0 score=
        fun z=>if live z then f z else 0:=by
      funext z
      exact actualOldProvenanceBranchWeightEq432 G V Owners live β ratio base score z
    rw [hEq]
    exact hf.ite hmLive measurable_const
  have Hprice:=actualOldReverseLocalOwnerLiveScalarPrice432 G V Owners hr β hβ c t hw hsum
    hNoInner hNum ratio b0 score F0 P0 B0 hF0 hB0 hratio hb0 hscore e R he Q C0 hQ
    hK hC hcap ha has d x hd hx hD hsmall hmF hFbound k hS hmP hP hm
  have hEq:∀z,‖actualOldReverseLocalOwnerScalarWeight432 G V Owners β ratio b0 score z‖*
        ‖actualComplexDensity Q β z‖=
      if live z then ‖f z‖*‖actualComplexDensity Q β z‖ else 0:=by
    intro z
    rw [actualOldProvenanceBranchWeightEq432 G V Owners live β ratio base score z]
    split <;> simp
  simp_rw [hEq] at Hprice
  exact Hprice

end
end XuGap.ActualGeneratedComponentIntegrated851
