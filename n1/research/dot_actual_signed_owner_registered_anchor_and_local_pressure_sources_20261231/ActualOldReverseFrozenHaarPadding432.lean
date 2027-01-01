import ActualCompleteRawRosterReindex
import ActualOldReversePhysicalFrozenRoster432

/-! Exact fixed-tag projection from one full fine-link proof-only
Haar bank to the actual generated frozen physical roster. Unused
fine links integrate mass one. There is no physical raw noise law
on active or tree coordinates; the actual selected z law and tree
values remain distinct. Applied separately at each held tag to its
actual fixed mask, this supports original rooted positive pre-sum
without pretending all selected records have the same support.
Source-only. -/
namespace XuGap.ActualOldReversePhysicalOwnerGeometryValues432
open MeasureTheory
open ActualCompleteRawRosterReindex ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section

variable {n:ℕ}[NeZero n]

/-- The literal physical frozen restriction of the proof-only
full raw Haar bank. F may be the actual frozen mask at a held
record/tag but may not be selected as a function of this V. -/
def actualOldFrozenHaarRestriction432(F:Finset (Link n))
    (V:Link n→SU2):{e:Link n//e∈F}→SU2:=
  fun e=>V e.val

/-- Product Haar projection for this literal physical index
set. Split by the genuine subset/complement equivalence; all
unused coordinates retain their normalized independent Haar. -/
theorem actualOldFrozenHaarRestrictionPreserving432(F:Finset (Link n)):
    MeasurePreserving (actualOldFrozenHaarRestriction432 F)
      (Measure.pi fun _ :Link n=>gaugeHaar)
      (Measure.pi fun _ :{e:Link n//e∈F}=>gaugeHaar):=by
  classical
  let I:Type:={e:Link n//e∈F}
  let J:Type:={e:Link n//e∉F}
  let e:I⊕J≃Link n:=queryComplementEquiv (fun p:Link n=>p∈F)
  let E:=rosterEquiv e
  have hE:=rosterEquiv_preserving e
  have hsplit:=measurePreserving_sumPiEquivProdPi (fun _ :I⊕J=>gaugeHaar)
  have hfst:MeasurePreserving (Prod.fst : (I→SU2)×(J→SU2)→(I→SU2))
      ((Measure.pi fun _ :I=>gaugeHaar).prod (Measure.pi fun _ :J=>gaugeHaar))
      (Measure.pi fun _ :I=>gaugeHaar):=measurePreserving_fst
  have hproj:Measurable (actualOldFrozenHaarRestriction432 F):=by
    apply measurable_pi_lambda
    intro i
    exact measurable_pi_apply i.val
  refine ⟨hproj,?_⟩
  rw [←hE.map_eq,Measure.map_map hproj hE.measurable]
  have he:(actualOldFrozenHaarRestriction432 F ∘ E)=
      (fun V:(I⊕J)→SU2=>V∘Sum.inl):=by
    funext V i
    change rosterEquiv e V i.val=V (Sum.inl i)
    rw [rosterEquiv_read]
    simp [e,queryComplementEquiv,i.property]
  rw [he]
  exact (hfst.comp hsplit).map_eq

/-- Exact integral under the whole proof-only padding equals
the integral on the actual genuine frozen subset at this held
tag. This is not a claim of independence between group payloads
or between the actual Gaussian and frozen Haar after weighting. -/
theorem actualOldFrozenHaarPaddingIntegral432(F:Finset (Link n))
    (f:({e:Link n//e∈F}→SU2)→ℂ)
    (hf:Integrable f (Measure.pi fun _ :{e:Link n//e∈F}=>gaugeHaar)):
    (∫V:Link n→SU2,f (actualOldFrozenHaarRestriction432 F V)
       ∂(Measure.pi fun _ :Link n=>gaugeHaar))=
      ∫U:{e:Link n//e∈F}→SU2,f U
       ∂(Measure.pi fun _ :{e:Link n//e∈F}=>gaugeHaar):=by
  have hp:=actualOldFrozenHaarRestrictionPreserving432 F
  rw [←hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hf.aestronglyMeasurable)).symm

end
end XuGap.ActualOldReversePhysicalOwnerGeometryValues432
