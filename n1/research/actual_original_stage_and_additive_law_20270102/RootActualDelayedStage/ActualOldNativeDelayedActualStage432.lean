import ActualOldNativeDelayedWeakRadiusScale432
import ActualOldNativeDelayedFixedBandScale432
import ActualOldNativeDelayedOwnerPriceAbsorption432
import ActualOldNativeWeakMismatchQuadraticRate432
namespace Step17Source.Occupied.Marked
open Filter Topology Asymptotics Step17Source.Occupied.HardTwo
noncomputable section
set_option maxHeartbeats 1300000

/-- The physical t is only comparable to gbar*S; the auxiliary quotient
is not a new running coupling. -/
theorem actualOldNativeDelayedComparableBand432(t:ℝ→ℝ)(ct Ct:ℝ)
    (hct:0<ct)(hCt:0≤Ct)
    (ht:∀ᶠ v in atTop,ct*Real.exp (-v/2)*Real.exp ((Real.log v)^2)≤t v∧
      t v≤Ct*Real.exp (-v/2)*Real.exp ((Real.log v)^2)):
    ∀ᶠ v in atTop,Real.exp (-v/2)≤t v∧0≤t v∧
      t v≤Ct*Real.exp (-v/2)*Real.exp ((Real.log v)^2):=by
  let g:ℝ→ℝ:=fun v=>t v/Real.exp ((Real.log v)^2)
  have hg:∀ᶠ v in atTop,ct*Real.exp (-v/2)≤g v∧g v≤Ct*Real.exp (-v/2):=by
    filter_upwards [ht] with v hv
    exact ⟨(le_div_iff₀ (Real.exp_pos _)).2 hv.1,(div_le_iff₀ (Real.exp_pos _)).2 hv.2⟩
  have he:∀ᶠ v in atTop,t v=g v*Real.exp ((Real.log v)^2):=
    Filter.Eventually.of_forall fun v=>(div_mul_cancel₀ _ (Real.exp_ne_zero _)).symm
  filter_upwards [actualOldNativeDelayedFixedBandScale432 g t ct Ct hct hCt hg he] with v hv
  exact ⟨hv.1,(Real.exp_nonneg _).trans hv.1,hv.2⟩

/-- Exact row mismatch and defect scalar caps. The factors 3 and 9 are
already in the raw ungauged caps; there is no second carry factor. -/
theorem actualOldNativeDelayedActualStage432
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (η Kf Kn Ke Kc:ℝ)(K:ℕ)(rt Dball:ℝ→ℕ)(r t tc:ℝ→ℝ)
    (cr Cr CD ct Ct Ccarry c:ℝ)
    (hcr:0<cr)(hCr:0≤Cr)(hCD:0≤CD)(hct:0<ct)(hCt:0≤Ct)
    (hη:0<η)(hKf:0≤Kf)(hKn:0≤Kn)(hKe:0≤Ke)(hKc:0≤Kc)
    (hcd:0≤row.cdout)(hcarry:0≤Ccarry)(hc:0<c)
    (hr:∀ᶠ v in atTop,0≤r v∧r v≤Cr*v^2)
    (hrt:∀ᶠ v in atTop,cr*v^2≤(rt v:ℝ))
    (hD:∀ᶠ v in atTop,(Dball v:ℝ)≤CD*v^2)
    (ht:∀ᶠ v in atTop,ct*Real.exp (-v/2)*Real.exp ((Real.log v)^2)≤t v∧
      t v≤Ct*Real.exp (-v/2)*Real.exp ((Real.log v)^2))
    (htc:∀ᶠ v in atTop,0≤tc v∧tc v≤2*t v):
    let δ:ℝ→ℝ:=fun v=>actualOldNativeOriginalWeakComparisonFinalCap432 step (Dball v+1) K (Real.exp (-(49:ℝ)/100*v))
    let E:ℝ→ℝ:=fun v=>
      (max 0 (max (actualOldNativeWeakMismatchQuadConstant432 step row η Kf Kn Ke Kc K)
        (actualOldNativeWeakMismatchTailConstant432 step row η Kf Kn Ke Kc K)))*
      ((δ v)^2+δ v*Real.exp (-(η/2)*(rt v:ℝ)))
    let G:=actualOldNativeLiftGeom432 η*actualOldNativeLiftGeom432 (η/2)
    ∀Knative:ℝ,0≤Knative→
      let DA:=G*(5184*Kf^2+1728*Kn^2+6912*Knative^2)*(2/η+2)*(step.L:ℝ)
      let DB:=G*(5184*Real.exp η*Kf^2+1728*Kn^2+6912*Knative^2)
      let B:ℝ→ℝ:=fun v=>9*(max 0 (max DA DB))*(δ v+Real.exp (-(η/2)*(rt v:ℝ)))
      (∀ᶠ v in atTop,0≤E v∧0≤B v∧
        3*(actualOldNativeMColDiffCap432 step.L (step.L*rt v) (rt v) η Kf Kn (δ v)*
          actualOldNativeE1GlobalCap432 step row η Ke (δ v) K+
          actualOldNativeMColCap432 step.L η Kf Kn*
            (actualOldNativeE1FineLocalCap432 row.cdfine η Ke (δ v) (step.L*rt v)+
              actualOldNativeE1NoiseLocalCap432 step.κ (δ v) K)+
          actualOldNativeE1FineLocalCap432 row.cdout η Kc (δ v) (rt v))≤E v∧
        9*(DA*δ v+DB*Real.exp (-(η/2)*(rt v:ℝ)))≤B v∧
        (row.cdout*(tc v)^4/8+6*(Ccarry*tc v)*E v+3*(Ccarry*tc v)^2*B v)*
         (256*(1+(2*r v+2))^4)≤c/4*(t v)^2):=by
  intro δ E G Knative hKnative DA DB B
  let CE:=max 0 (max (actualOldNativeWeakMismatchQuadConstant432 step row η Kf Kn Ke Kc K)
    (actualOldNativeWeakMismatchTailConstant432 step row η Kf Kn Ke Kc K))
  let CB:=9*max 0 (max DA DB)
  have hCE:0≤CE:=le_max_left _ _
  have hCB:0≤CB:=mul_nonneg (by norm_num) (le_max_left _ _)
  have hband:=actualOldNativeDelayedComparableBand432 t ct Ct hct hCt ht
  obtain ⟨Cδ,hCδ,hδ⟩:=actualOldNativeDelayedWeakRadiusScale432 step K Dball CD hCD hD
  have hE:∀ᶠ v in atTop,0≤E v∧E v≤CE*((δ v)^2+δ v*Real.exp (-(η/2)*(rt v:ℝ))):=by
    filter_upwards [hδ] with v hv
    exact ⟨mul_nonneg hCE (add_nonneg (sq_nonneg _) (mul_nonneg hv.1 (Real.exp_nonneg _))),le_rfl⟩
  have hB:∀ᶠ v in atTop,0≤B v∧B v≤CB*(δ v+Real.exp (-(η/2)*(rt v:ℝ))):=by
    filter_upwards [hδ] with v hv
    exact ⟨mul_nonneg hCB (add_nonneg hv.1 (Real.exp_nonneg _)),le_rfl⟩
  obtain ⟨hElim,hBlim⟩:=actualOldNativeDelayedWeakScaleBudgets432
    (fun v=>(rt v:ℝ)) t δ E B cr η Cδ CE CB hcr hη hCδ hCE hCB hrt (hband.mono fun _ hv=>hv.1) hδ hE hB
  have hT:=actualOldNativeDelayedTScale432 t Ct hCt (hband.mono fun _ hv=>hv.2)
  have hDelay:=actualOldNativeDelayedOwnerPriceAbsorption432 r t tc E B Cr row.cdout Ccarry c hCr hcd hcarry hc
    hr (hband.mono fun _ hv=>(Real.exp_pos _).trans_le hv.1) htc (hE.mono fun _ hv=>hv.1) (hB.mono fun _ hv=>hv.1) hT hElim hBlim
  filter_upwards [hE,hB,hδ,hDelay] with v hEv hBv hδv hDv
  refine ⟨hEv.1,hBv.1,?_,?_,hDv⟩
  · apply le_trans (actualOldNativeWeakMismatchQuadraticRate432 step row η Kf Kn Ke Kc K (rt v) (δ v) step.hL hη hKf hKn hKe hKc hδv.1)
    have h1:actualOldNativeWeakMismatchQuadConstant432 step row η Kf Kn Ke Kc K≤CE:=(le_max_left _ _).trans (le_max_right _ _)
    have h2:actualOldNativeWeakMismatchTailConstant432 step row η Kf Kn Ke Kc K≤CE:=(le_max_right _ _).trans (le_max_right _ _)
    calc
      _≤CE*(δ v)^2+CE*(δ v*Real.exp (-(η/2)*(rt v:ℝ))):=add_le_add
        (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (mul_nonneg hδv.1 (Real.exp_nonneg _)))
      _=E v:=by dsimp [E,CE];ring
  · have h1:DA≤max 0 (max DA DB):=(le_max_left _ _).trans (le_max_right _ _)
    have h2:DB≤max 0 (max DA DB):=(le_max_right _ _).trans (le_max_right _ _)
    calc
      _≤9*(max 0 (max DA DB)*δ v+max 0 (max DA DB)*Real.exp (-(η/2)*(rt v:ℝ))):=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h1 hδv.1)
          (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _))) (by norm_num)
      _=B v:=by dsimp [B];ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDelayedComparableBand432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDelayedActualStage432
