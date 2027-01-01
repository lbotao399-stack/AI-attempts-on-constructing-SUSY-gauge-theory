import ActualChronologicalFullSelectedIntegrated432
import Step05ActualFirstMarkedPolynomialHolder432

/-! Actual marked polynomial hCost variant of the original exact full selected chronology. The physical score and marked envelope stay separate in the pointwise bound, multiply only as a positive polynomial input of the SAME original real/complex used Gaussian receiver. Actual full selected chronological joined coefficient: raw/old
ordered source, whole comparison CAR, physical long path W and
actual selected local graph/closed scalar factors through the SAME
mandatory/frozen/ratio/rare/score measure. The first incidence
divisor was applied inside held W; no second local normalization.
All physical analytic suppliers are guarded by whole-vector live.
Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualGeneratedOwnerData851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualSeedOwnerCardinality851 XuGap.ActualInnerUnionReserve851
  XuGap.ActualExteriorCoefficientRead851 NativeSchwartz
open MeasureTheory Matrix
open scoped BigOperators Matrix ENNReal
variable {ι γ κ χ:Type}[Fintype ι][DecidableEq ι][Fintype γ][Fintype κ][Fintype χ]
local notation "Z" => (ι→ℝ)
variable {N M:ℕ+}
variable (Graph Log:ActualHeldPathFamily Z (Slot M) (Slot M))
variable {Old OwnerKey K0 Optional:Type*}[Fintype Old][DecidableEq Old]
  [DecidableEq OwnerKey][DecidableEq K0][DecidableEq Optional]
local instance : Fintype (ActualPostGraphKey Graph.shape):=by
  letI:∀i j:Slot M,Fintype (Graph.shape.Path i j):=Graph.shape.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey Log.shape):=by
  letI:∀i:Slot M,Fintype (Log.shape.Path i i):=fun i=>Log.shape.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey Graph.shape):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey Log.shape):=Classical.decEq _
variable (mult:ActualStageExponentKey Graph.shape Log.shape Old→ℕ)
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (Bset:Finset OwnerKey)(Kset:Finset K0)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)
variable (raw:Z→Paper.Grassmann N)(old:Z→InheritedPhysicalExt N)
variable (comparison:Z→List (List (PhysicalComparisonTerm (Slot N))))
variable (Pplus J Pc Pminus P M0 Mc:ActualHeldPathFamily Z (Slot N) (Slot N))
variable (Ep:ActualHeldPathFamily Z (Slot M) (Slot N))
variable (Eh:ActualHeldPathFamily Z (Slot N) (Slot M))

variable {Y Seed F B C K A H Fr De Tag Pr:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))

theorem actualFirstMarkedChronologicalSelectedVector_integrated432
    (hr:0≤G.r)(hdia:∀l x,x∈G.anchors l→∀y,y∈G.anchors l→dist x y≤8*G.r)
    (hfroz:∀l∈G.frozen,∃s,G.fsite l∈originalFullSeedHalo851 G.sites G.r s)
    (h:ℝ)(β:ℂ)(hβ:0<β.re)(Q C0:Matrix ι ι ℝ)(hQ:Q.PosDef)
    (c0 t μ lam:ℝ)(packet:Z→ℝ)(hmPacket:Measurable packet)(ht:0<t)(hμ:0≤μ)
    (hlam:0≤lam)(hλ:lam≤β.re*μ*t/2)
    (Mres:Z→originalFullSeedComponent851 G.sites G.r→ℝ)(hM:∀z owner,0≤Mres z owner)
    (hN:∀owner,0<nativeOwnerCount G.sites G.r owner)
    (hw:∀j,0≤G.w j)(hsum:∑j,G.w j=1)
    (hNoInner:∀owner j p,actualInnerUnionMask G.sites G.r owner (G.affine j p)=true→G.selected j p=false)
    (ratio:γ→Z→ℂ)(score:Z→ℂ)(e:κ×χ↪ι)(R:ℝ)
    (F0:γ→Z→ℝ)(hF0:∀g z,0≤F0 g z)(P0 PW:Z→ℝ)(B0:ℝ)(hB0:0≤B0)
    (s b:ℝ)(hh:0<h)(hb:0<b)(hs:0≤s)
    (hPacket:∀z,actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→
      letI:=Classical.decEq (originalFullSeedComponent851 G.sites G.r)
      packet z≤∑ owner∈Finset.univ.image (originalFullSeedOwner851 G.sites G.r),Mres z owner)
    (hNum:∀z,actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→∀owner,GeneratedOwnerNumerics G.sites G.r owner
      G.fine G.noise G.coarse G.compl G.affine (V.rows z) G.w G.selected (V.cur z) (V.mean z)
      β G.frozen G.fsite (V.sg z) G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr
      (V.detLog z) (V.likelihood z) (V.profile z) c0 t)
    (hMag:∀z,∀live:actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z,∀owner,
      c0*t^2*(nativeOwnerCount G.sites G.r owner:ℝ)+μ*t*Mres z owner≤
        (hNum z live owner).E-(hNum z live owner).L)
    (hratio:∀z,actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→∀g,‖ratio g z‖≤F0 g z)
    (hscore:∀z,actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→‖score z‖≤P0 z)
    (wD:∀z,actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→
        XuGap.ActualThreeListCompleteWick851.weightGEOne (Graph.at z))
    (wS:∀z,actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→
        XuGap.ActualThreeListCompleteWick851.weightGEOne (Log.at z))
    (hO:∀z,actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→
      PathRow (OriginalActualThreeListOpenPairPaths851.actualOpenPath (Pplus.at z) (J.at z) (Pc.at z)
        (Pminus.at z) (P.at z) (Ep.at z) (Eh.at z)) s)
    (hPair:∀z,actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→
      PathRow (OriginalActualThreeListOpenPairPaths851.actualContinuedPairPath (Pplus.at z) (J.at z)
        (Pc.at z) (Pminus.at z) (P.at z) (M0.at z) (Mc.at z)) b)
    (wO:∀z,actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→
      XuGap.ActualThreeListCompleteWick851.weightGEOne
      (OriginalActualThreeListOpenPairPaths851.actualOpenPath (Pplus.at z) (J.at z) (Pc.at z)
        (Pminus.at z) (P.at z) (Ep.at z) (Eh.at z)))
    (wPair:∀z,actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→
      XuGap.ActualThreeListCompleteWick851.weightGEOne
      (OriginalActualThreeListOpenPairPaths851.actualContinuedPairPath (Pplus.at z) (J.at z)
        (Pc.at z) (Pminus.at z) (P.at z) (M0.at z) (Mc.at z)))
    (hCost:∀z,actualChronologicalSelectedLive Graph Log mult L cutN Bset Kset O read c raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z→
      actualChronologicalHeldWPrice Graph Log mult L cutN Bset Kset O read c raw old comparison h s b z≤B0*PW z):
    {Kc Dc ac Sc Sw:ℝ}(hK:0<Kc)(hC:(β.re • Q)*C0=1)
    (hcap:(Kc • (1:Matrix ι ι ℝ)-C0).PosSemidef)(ha:0≤ac)(has:2*ac≤1/(2*Kc))
    (d:γ→ι→ℝ)(x:γ→ℝ)(hd:∀g i,0≤d g i)(hx:∀g,0≤x g)
    (hD:∀g,∑i,d g i≤Dc)(hsmall:∀i,16*(∑g,d g i*x g)≤1/(2*Kc))
    (hmF:∀g,Measurable (F0 g))(hFbound:∀g z,F0 g z≤x g*Real.exp (2*x g*(1+∑i,d g i*(z i)^2)))
    (k m:ℕ)(hSc:0≤Sc)(hSw:0≤Sw)(hmP:Measurable P0)(hmW:Measurable PW)
    (hP:∀z,0≤P0 z ∧ P0 z≤Sc*(1+∑i,(z i)^2)^k)
    (hPW:∀z,0≤PW z ∧ PW z≤Sw*(1+∑i,(z i)^2)^m)
    (hf:∀out:Finset (EndLabel (Slot M)),Measurable (fun z=>
      actualOutputCoefficient out (actualChronologicalSelectedVector Graph Log mult L cutN
      Bset Kset O read c raw old comparison Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R z))):
    let Vout:=actualChronologicalSelectedVector Graph Log mult L cutN Bset Kset O read c
      raw old comparison Pplus J Pc Pminus P M0 Mc Ep Eh G V h β ratio score e R
    let f:=fun z=>((Real.exp (lam*packet z)*actualExteriorL1 (Vout z):ℝ):ℂ)
    let B:=Real.exp (-(β.re*c0*t^2/2)*(Fintype.card Seed:ℝ))*B0
    let price:=ENNReal.ofReal B*
      (ENNReal.ofReal ((∏g,x g)^4*Real.exp ((8+16*Kc*Dc)*(∑g,x g))))^(1/4:ℝ)*
      (ENNReal.ofReal (Real.exp ((2*ac*Kc*(Fintype.card χ:ℝ)-ac*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
      (ENNReal.ofReal ((Sc*Sw)^2*((2*(k+m)).factorial:ℝ)*
          (4*(1+Kc)*((Fintype.card ι:ℝ)+1))^(2*(k+m))*Real.exp (3/4)))^(1/2:ℝ)
    (∫⁻ z,∑out:Finset (EndLabel (Slot M)),ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z*
       ((Real.exp (lam*packet z):ℂ)*actualOutputCoefficient out (Vout z))‖)≤
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price ∧
    Integrable (fun z=>MagneticGrid.originalJoinedDensity944 Q β z*f z) :=by
  classical
  intro Vout f B price
  have hmTilt:Measurable (fun z:Z=>Real.exp (lam*packet z)):=by fun_prop
  have hmSum:Measurable (fun z:Z=>actualExteriorL1 (Vout z)):=by
    unfold actualExteriorL1
    exact Finset.measurable_sum _ (fun out _=>(hf out).norm)
  have hfm:Measurable f:=Complex.continuous_ofReal.measurable.comp (hmTilt.mul hmSum)
  have hnorm:∀z,‖f z‖=Real.exp (lam*packet z)*actualExteriorL1 (Vout z):=by
    intro z
    dsimp [f]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    exact mul_nonneg (Real.exp_nonneg _) (actualExteriorL1_nonneg _)
  have hB:0≤B:=by dsimp [B]; positivity
  have he:∀z,ENNReal.ofReal ‖f z‖≤ENNReal.ofReal (B*(∏g,F0 g z)*(P0 z*PW z))*
      ({z:Z|∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2}.indicator (fun _=>1) z):=by
    intro z
    by_cases hz:∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2
    · rw [Set.indicator_of_mem (show z∈{z:Z|∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2} from hz),mul_one]
      apply ENNReal.ofReal_le_ofReal
      have hv:=actualChronologicalSelectedVector_cap Graph Log mult L cutN Bset Kset O read c
        raw old comparison Pplus J Pc Pminus P M0 Mc Ep Eh G V hr hdia hfroz h β hβ.le
        c0 t μ lam (packet z) ht hμ hlam hλ (Mres z) (hM z) hN hw hsum hNoInner
        z ratio score e R (fun g=>F0 g z) (fun g=>hF0 g z) (P0 z) (B0*PW z) (hP z).1 (mul_nonneg hB0 (hPW z).1) s b hh hb hs
        (hPacket z) (hNum z) (hMag z) (hratio z) (hscore z) (wD z) (wS z) (hO z) (hPair z)
        (wO z) (wPair z) (hCost z)
      rw [hnorm]
      exact hv.trans_eq (by dsimp [B]; ring)
    · have hzero:Vout z=0:=by simp [Vout,actualChronologicalSelectedVector,hz]
      simp [f,hzero,Step17Source.Occupied.HardTwo.actualExteriorL1_zero',hz]
  have hReal: (∫⁻ z,ENNReal.ofReal ‖f z‖ ∂originalGaussianMeasure944 (β.re • Q))≤price:=by
    apply (lintegral_mono he).trans
    exact actualFirstMarkedPolynomialComponent432 C0 (β.re • Q) hK
      (originalPositiveCovarianceScale944 hQ hβ) hC hcap ha has e d x F0 hd hx hD hsmall hF0 hmF
      hFbound k m P0 PW hSc hSw hmP hmW hP hPW hB
  have hfinite:price≠⊤:=by
    unfold price
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) ?_) ?_
    all_goals exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hsumNorm:∀z,(∑out:Finset (EndLabel (Slot M)),ENNReal.ofReal
      ‖MagneticGrid.originalJoinedDensity944 Q β z*
        ((Real.exp (lam*packet z):ℂ)*actualOutputCoefficient out (Vout z))‖)=
      ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z*f z‖:=by
    intro z
    rw [←ENNReal.ofReal_sum_of_nonneg (fun out _=>norm_nonneg _)]
    congr 1
    simp only [norm_mul,hnorm z,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    unfold actualExteriorL1
    rw [←Finset.mul_sum,←Finset.mul_sum]
  constructor
  · simp_rw [hsumNorm]
    rw [originalSelectedSignedL1_851 Q hQ β hβ f hfm]
    exact mul_le_mul_right hReal _
  · exact originalSelectedSignedIntegrable851 Q hQ β hβ f hfm price hfinite hReal

end Step17Source.Occupied.Marked
