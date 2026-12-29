import XuGap.ActualCommonLorentzSample
noncomputable section
open Set MeasureTheory
open scoped SchwartzMap InnerProductSpace ComplexConjugate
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

include hPoint hMP in
theorem actualCommonLorentz_atom_act (A:ActualGroundAtom F) (v:S.resolution.smooth):
    R.transform a (A.field.val.act v)=
      (mix A.i).sum (fun j c=>c•(F.smear j (actualLorentzProfile (R.position a) A.f)).act
        (R.transform a v)):=by
  let w:=R.transform a (A.field.val.act v)
  let w':=(mix A.i).sum (fun j c=>c•(F.smear j (actualLorentzProfile (R.position a) A.f)).act
        (R.transform a v))
  have h (u:S.resolution.smooth):⟪(R.transform a u:H),(w:H)⟫_ℂ=
      ⟪(R.transform a u:H),(w':H)⟫_ℂ:=by
    unfold w w'
    change ⟪_,(R.transform a ((F.smear A.i A.f).act v):H)⟫_ℂ=_
    rw [actualCommonLorentz_sample R a mix hPoint hMP A.i A.f A.compact u v]
    simp only [Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul,inner_sum,inner_smul_right]
  let u:=R.transform a⁻¹ (w-w')
  have hu:R.transform a u=w-w':=by
    apply Subtype.ext
    change (R.motion a).W ((R.motion a⁻¹).W (w-w':S.resolution.smooth))=(w-w':S.resolution.smooth)
    rw [←R.product,mul_inv_cancel,R.one]
  have hh:=h u
  rw [hu] at hh
  have hz:⟪((w-w':S.resolution.smooth):H),((w-w':S.resolution.smooth):H)⟫_ℂ=0:=by
    rw [Submodule.coe_sub,inner_sub_right,←Submodule.coe_sub,hh,sub_self]
  exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp hz))

include hPoint hMP in
theorem actualCommonLorentz_atom (A:ActualGroundAtom F):
    ∃ q:List (ActualGroundAtom F)→₀ℂ,
      ∀ v:S.resolution.smooth,
      R.transform a (A.field.val.act v)=
        q.sum (fun l c=>c•actualGroundAtomAct l (R.transform a v)):=by
  classical
  let b (j:ι):ActualGroundAtom F:=⟨j,actualLorentzProfile (R.position a) A.f,
    actualLorentzProfile_compact _ A.f A.compact⟩
  let q:List (ActualGroundAtom F)→₀ℂ:=(mix A.i).sum (fun j c=>Finsupp.single [b j] c)
  refine ⟨q,?_⟩
  intro v
  let B := Finsupp.linearCombination ℂ (fun l:List (ActualGroundAtom F)=>
      actualGroundAtomAct l (R.transform a v))
  change _=B q
  rw [actualCommonLorentz_atom_act R a mix hPoint hMP A v]
  unfold q
  simp only [Finsupp.sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change _=(Finsupp.linearCombination ℂ _) (Finsupp.single [b j] ((mix A.i) j))
  rw [Finsupp.linearCombination_single,actualGroundAtomAct_cons,actualGroundAtomAct_nil,Module.End.mul_apply]
  rfl

#print axioms XuGap.actualCommonLorentz_atom_act
#print axioms XuGap.actualCommonLorentz_atom
end XuGap
