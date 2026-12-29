import XuGap.ActualCommonLorentzProfile
noncomputable section
open Set MeasureTheory
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H ι L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (R:LorentzAction S L) (a:L)
  (mix:ι→ι→₀ℂ)
  (hPoint:∀ i x u v,(F.form i).read x u v=
    (mix i).sum (fun j c=> c*(F.form j).read (R.position a x)
      (R.transform a u) (R.transform a v)))
  (hMP:MeasurePreserving (R.position a) volume volume)

include hMP in
theorem actualCommonLorentz_sample_term (j:ι) (f:SpaceTest) (u v:S.resolution.smooth):
    (∫ x, f x*(F.form j).read (R.position a x) (R.transform a u) (R.transform a v))=
    ∫ y,actualLorentzProfile (R.position a) f y*(F.form j).read y
      (R.transform a u) (R.transform a v):=by
  let G:Momentum≃L[ℝ]Momentum:=(R.position a).toContinuousLinearEquiv
  have hmeas:MeasurableEmbedding ((R.position a):Momentum→Momentum):=
    G.toHomeomorph.measurableEmbedding
  have h:=hMP.integral_comp hmeas (fun y=>actualLorentzProfile (R.position a) f y*
    (F.form j).read y (R.transform a u) (R.transform a v))
  simpa only [actualLorentzProfile_apply,LinearEquiv.symm_apply_apply] using h

include hPoint hMP in
theorem actualCommonLorentz_sample (i:ι) (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ))
    (u v:S.resolution.smooth):
    ⟪(R.transform a u:H),(R.transform a ((F.smear i f).act v):H)⟫_ℂ=
      (mix i).sum (fun j c=>c*⟪(R.transform a u:H),
        ((F.smear j (actualLorentzProfile (R.position a) f)).act (R.transform a v):H)⟫_ℂ):=by
  change ⟪(R.motion a).W (u:H),(R.motion a).W ((F.smear i f).act v:H)⟫_ℂ=_
  rw [LinearIsometryEquiv.inner_map_map,F.sample i f hf]
  rw [show (fun x=>f x*(F.form i).read x u v)=(fun x=>f x*(mix i).sum
    (fun j c=>c*(F.form j).read (R.position a x) (R.transform a u) (R.transform a v))) from by
      funext x
      rw [hPoint i x u v]]
  simp only [Finsupp.sum,Finset.mul_sum]
  simp_rw [F.sample _ _ (actualLorentzProfile_compact _ f hf)]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [show (fun x=> f x*((mix i) j*(F.form j).read (R.position a x)
       (R.transform a u) (R.transform a v)))=(fun x=>(mix i) j*(f x*(F.form j).read (R.position a x)
       (R.transform a u) (R.transform a v))) from by funext x; ring,
       integral_const_mul,actualCommonLorentz_sample_term R a hMP j f u v]
  · intro j _
    apply Continuous.integrable_of_hasCompactSupport
    · exact f.continuous.mul (continuous_const.mul (((F.form j).continuous _ _).comp
        (R.position a).toContinuousLinearEquiv.continuous))
    · apply HasCompactSupport.mul_right hf

#print axioms XuGap.actualCommonLorentz_sample_term
#print axioms XuGap.actualCommonLorentz_sample
end XuGap
