import B7ActualOldOriginalAPCommonGaugeBulk432

/-! Original literal seam-dependent weight support has surface-order
cardinality at most 12 n^3. No volume-dependent unproved graph factor. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
variable (n:ℕ)[NeZero n]
abbrev Transverse := Fin n×Fin n×Fin n

def coordSiteEquiv (μ:Fin 4):Site n≃Fin n×Transverse n:=
  if μ=0 then Equiv.refl _
  else if μ=1 then
    ⟨fun x=>(x.2.1,x.1,x.2.2.1,x.2.2.2),fun x=>(x.2.1,x.1,x.2.2.1,x.2.2.2),fun x=>rfl,fun x=>rfl⟩
  else if μ=2 then
    ⟨fun x=>(x.2.2.1,x.1,x.2.1,x.2.2.2),fun x=>(x.2.1,x.2.2.1,x.1,x.2.2.2),fun x=>rfl,fun x=>rfl⟩
  else
    ⟨fun x=>(x.2.2.2,x.1,x.2.1,x.2.2.1),fun x=>(x.2.1,x.2.2.1,x.2.2.2,x.1),fun x=>rfl,fun x=>rfl⟩

theorem coordSiteEquiv_first (μ:Fin 4)(x:Site n):(coordSiteEquiv n μ x).1=coord x μ:=by
  fin_cases μ <;> rfl

theorem wrap_transverse_injective (μ:Fin 4):
    Function.Injective (fun x:{x:Site n//(coord x μ).val+1=n}=>
      (coordSiteEquiv n μ x.1).2):=by
  intro x y h
  apply Subtype.ext
  apply (coordSiteEquiv n μ).injective
  apply Prod.ext
  · rw [coordSiteEquiv_first,coordSiteEquiv_first]
    apply Fin.ext
    have hx:=x.2
    have hy:=y.2
    omega
  · exact h

abbrev OrderedPair:={p:Fin 4×Fin 4//p.1<p.2}
def activeSeam (p:Face n):Prop:=p.2.1<p.2.2 ∧ ¬commonFace p

local instance : Fintype {p:Face n//activeSeam n p}:=Fintype.ofFinite _

def seamEncode (p:{p:Face n//activeSeam n p}):OrderedPair×(Transverse n⊕Transverse n):=by
  classical
  exact (⟨p.1.2,p.2.1⟩,if (coord p.1.1 p.1.2.1).val+1=n then
    .inl (coordSiteEquiv n p.1.2.1 p.1.1).2 else
    .inr (coordSiteEquiv n p.1.2.2 p.1.1).2)

theorem seamEncode_injective:Function.Injective (seamEncode n):=by
  classical
  intro p q h
  have hpq:p.1.2=q.1.2:=congrArg (fun a=>a.1.1) h
  have hμ:p.1.2.1=q.1.2.1:=congrArg Prod.fst hpq
  have hν:p.1.2.2=q.1.2.2:=congrArg Prod.snd hpq
  have hs:=congrArg Prod.snd h
  unfold seamEncode at hs
  by_cases hp:(coord p.1.1 p.1.2.1).val+1=n <;>
    by_cases hq:(coord q.1.1 q.1.2.1).val+1=n
  · simp only [hp,hq,if_true,Sum.inl.injEq] at hs
    apply Subtype.ext
    apply Prod.ext _ hpq
    exact congrArg Subtype.val (wrap_transverse_injective n p.1.2.1
      (a₁:=⟨p.1.1,hp⟩) (a₂:=⟨q.1.1,hμ.symm ▸ hq⟩) (by simpa [hμ] using hs))
  · simp [hp,hq] at hs
  · simp [hp,hq] at hs
  · simp only [hp,hq,if_false,Sum.inr.injEq] at hs
    have hp':(coord p.1.1 p.1.2.2).val+1=n:=by
      by_contra hc
      exact p.2.2 ⟨hp,hc⟩
    have hq':(coord q.1.1 q.1.2.2).val+1=n:=by
      by_contra hc
      exact q.2.2 ⟨hq,hc⟩
    apply Subtype.ext
    apply Prod.ext _ hpq
    exact congrArg Subtype.val (wrap_transverse_injective n p.1.2.2
      (a₁:=⟨p.1.1,hp'⟩) (a₂:=⟨q.1.1,hν.symm ▸ hq'⟩) (by simpa [hν] using hs))

theorem activeSeam_card_le : Fintype.card {p:Face n//activeSeam n p}≤12*n^3:=by
  have h:=Fintype.card_le_of_injective _ (seamEncode_injective n)
  have hp:Fintype.card OrderedPair=6:=by decide
  simp [Fintype.card_prod,Fintype.card_sum,hp,Transverse,pow_succ,pow_two,mul_assoc] at h ⊢
  omega

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.activeSeam_card_le
