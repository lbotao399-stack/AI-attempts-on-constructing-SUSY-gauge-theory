import FreeRosterHeatActual

/-! All analytic regularity of the literal annihilated finite kernel
follows from measurable L² input, a.e. positive removal weight,
and integrable literal roster moment. This is not a state-domain
assumption or a point evaluation of an unbounded field. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LinearJets.RadialGaussian
open FreeEnergyChoicesLite

theorem selectedWeighted_integrable{m n r s:ℕ}(β:ℝ)(hβ:0<β)
    (A:Sector(m+r)(n+s)→ℂ)(hA:AEStronglyMeasurable A(sectorMeasure(m+r)(n+s)))
    (h2:Integrable(fun x=>‖A x‖^2)(sectorMeasure(m+r)(n+s)))
    (f:Fin m→Fin(m+r))(g:Fin n→Fin(n+s))
    (hf:f∈chosen m(m+r))(hg:g∈chosen n(n+s)):
    Integrable(selectedWeighted β A f g)(sectorMeasure(m+r)(n+s)):=by
  let C:ℝ:=((m.factorial:ℝ)*(n.factorial:ℝ))/β^(m+n)
  apply (h2.const_mul C).mono'
  · unfold selectedWeighted selectedWeight particleEnergy energy
    fun_prop
  · filter_upwards [] with x
    have pos(f':Fin m→Fin(m+r))(g':Fin n→Fin(n+s)):
        0≤selectedWeighted β A f' g' x:=by unfold selectedWeighted selectedWeight;positivity
    rw[Real.norm_eq_abs,abs_of_nonneg(pos f g)]
    calc
      _≤∑ g'∈chosen n(n+s),selectedWeighted β A f g' x:=
        Finset.single_le_sum(fun g' _=>pos f g')hg
      _≤∑ f'∈chosen m(m+r),∑ g'∈chosen n(n+s),selectedWeighted β A f' g' x:=
        Finset.single_le_sum(fun f' _=>Finset.sum_nonneg(fun g' _=>pos f' g'))hf
      _≤_:=sumSelected_bound β hβ A x

/-- Minimal measurability ingredients before the heat argument.
The concrete finite word amplitudes and concrete roster waves satisfy
these by finite sums/products and integration over compact positive
ordered slabs. No independent annihilated output bound is assumed. -/
structure AnnInputRegularity : Prop where
  valid : ∀ l:List Factor,∀ star:Bool,∀x:E4,∀β>0,
    ∀ n(c:Fin n→ℂ)(F:Fin n→Wd),(∀i,Positive(F i))→∀r s,
    let m:=(evenRoster l).length
    let k:=(oddRoster l).length
    let U:=rosterMode l x star
    let A:=combinedAmp c F(m+r)(k+s)
    sectorNormSym A ∧
    Measurable A ∧
    Integrable(fun z=>‖A z‖^2)(sectorMeasure(m+r)(k+s)) ∧
    Measurable U ∧
    (∀ᵐ q ∂sectorMeasure m k, 0<removalWeight m k β q) ∧
    Integrable(fun q=>‖U q‖^2/removalWeight m k β q)(sectorMeasure m k)

theorem actual_ann_integrability(H:AnnInputRegularity):ActualAnnIntegrability:=by
  constructor
  intro l star x β hβ n c F hF r s
  let m:=(evenRoster l).length
  let k:=(oddRoster l).length
  let μ:=sectorMeasure m k
  let ν:=sectorMeasure r s
  let U:=rosterMode l x star
  let A:=combinedAmp c F(m+r)(k+s)
  obtain⟨hSym,hA,h2,hU,hpos,hUI⟩:=H.valid l star x β hβ n c F hF r s
  have selected : ∀f∈chosen m(m+r),∀g∈chosen k(k+s),
      Integrable(selectedWeighted β A f g)(sectorMeasure(m+r)(k+s)):=
    fun f hf g hg=>selectedWeighted_integrable β hβ A hA.aestronglyMeasurable h2 f g hf hg
  have castE:(fun i:Fin m=>i.castAdd r)∈chosen m(m+r):=by simp[chosen,Fin.castAdd_injective]
  have castO:(fun j:Fin k=>j.castAdd s)∈chosen k(k+s):=by simp[chosen,Fin.castAdd_injective]
  have hc:Integrable(canonicalRemoval β A)(sectorMeasure(m+r)(k+s)):=
    selected _ castE _ castO
  have hw:Integrable(fun z:Sector m k×Sector r s=>weightedRemaining β A z.1 z.2)(μ.prod ν):=by
    simpa[weightedRemaining_join] using
      ((sectorJoinMeasure m k r s).integrable_comp_emb
        (sectorSplitEquiv m k r s).symm.measurableEmbedding).mpr hc
  have hW:Integrable(fun z:Sector r s×Sector m k=>weightedRemaining β A z.2 z.1)(ν.prod μ):=
    (measurePreserving_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hw
  have hPm:Measurable(fun z:Sector r s×Sector m k=>
      conj(U z.2)*heatDamp(m+r)(k+s)β(joinSector z.2 z.1)*A(joinSector z.2 z.1)):=by
    unfold heatDamp particleEnergy energy
    fun_prop
  have hM:AEStronglyMeasurable(annihilateHeat β U A)ν:=by
    -- Parameter integral measurability requires no integrability
    -- on exceptional p. The integral uses totalized value there.
    unfold annihilateHeat
    exact hPm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  have hp:∀ᵐ p ∂ν,‖annihilateHeat β U A p‖^2≤
      removalMoment β U*(∫ q,weightedRemaining β A q p∂μ):=by
    filter_upwards[hW.prod_left_ae] with p hV
    exact annihilate_point_bound β U A p hU.aestronglyMeasurable
      (by unfold heatDamp particleEnergy energy;fun_prop)
      (by unfold removalWeight momentumProduct particleEnergy energy;fun_prop)
      hpos hUI hV
  have hi:Integrable(fun p=>‖annihilateHeat β U A p‖^2)ν:=by
    apply (hW.integral_prod_left.const_mul (removalMoment β U)).mono'
      ((hM.norm.pow 2))
    filter_upwards[hp] with p he
    rwa[Real.norm_eq_abs,abs_of_nonneg(sq_nonneg _)]
  exact ⟨hSym,hp,hM,hi,h2,selected,hW⟩

#print axioms LinearJets.RadialGaussian.selectedWeighted_integrable
#print axioms LinearJets.RadialGaussian.actual_ann_integrability
end LinearJets.RadialGaussian
