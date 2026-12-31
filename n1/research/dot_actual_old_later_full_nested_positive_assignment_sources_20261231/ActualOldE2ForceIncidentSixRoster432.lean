import ActualOldE2ForceTruePlaquetteRotorGeometry432

/-! Exact six actual positive plaquettes incident on a true
stored positive link on nontrivial old physical torus.
The finite key is other direction plus lower/upper face.
No all-volume choice remains in this local marked force.
Source-only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldRetreatAdvance432(x:Site n)(μ:Fin 4):retreat (advance x μ) μ=x:=by
  fin_cases μ <;> simp [advance,retreat]

theorem actualOldAdvanceRetreat432(x:Site n)(μ:Fin 4):advance (retreat x μ) μ=x:=by
  fin_cases μ <;> simp [advance,retreat]

abbrev ActualOldIncidentFaceKey432(e:Link n):Type:=
  {μ:Fin 4 // μ≠e.2}×Bool

def actualOldIncidentFace432(e:Link n)(d:ActualOldIncidentFaceKey432 e):OldPlaquetteIndex n:=
  let μ:=d.1.val
  let x:=if d.2 then retreat e.1 μ else e.1
  if e.2<μ then (x,e.2,μ) else (x,μ,e.2)

theorem actualOldIncidentFace_mem432(e:Link n)(d:ActualOldIncidentFaceKey432 e):
    actualOldIncidentFace432 e d∈actualOldPhysicalDensityHitRoster e:=by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases d with ⟨⟨μ,hμ⟩,b⟩
  rcases lt_or_gt_of_ne hμ with h|h <;> cases b <;>
    simp [actualOldIncidentFace432,actualOldPlaquetteRead,h,not_lt_of_ge h.le,
      actualOldAdvanceRetreat432]

/-- Every actual retained positive face has one of these
literal keys. The original stored predecessor determines
which side; no arbitrary extra face is inserted. -/
theorem actualOldIncidentFace_surj432(e:Link n)(p:OldPlaquetteIndex n)
    (hp:p∈actualOldPhysicalDensityHitRoster e):
    ∃d:ActualOldIncidentFaceKey432 e,actualOldIncidentFace432 e d=p:=by
  have h: p.2.1<p.2.2∧e∈actualOldPlaquetteRead p:=(Finset.mem_filter.mp hp).2
  rcases p with ⟨v,ρ,σ⟩
  simp only [actualOldPlaquetteRead,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with ⟨hρσ,h|h|h|h⟩
  · subst e
    exact ⟨(⟨σ,(ne_of_lt hρσ).symm⟩,false),by simp [actualOldIncidentFace432,hρσ]⟩
  · subst e
    exact ⟨(⟨ρ,ne_of_lt hρσ⟩,true),by simp [actualOldIncidentFace432,
      not_lt_of_ge hρσ.le,actualOldRetreatAdvance432]⟩
  · subst e
    exact ⟨(⟨σ,(ne_of_lt hρσ).symm⟩,true),by simp [actualOldIncidentFace432,
      hρσ,actualOldRetreatAdvance432]⟩
  · subst e
    exact ⟨(⟨ρ,ne_of_lt hρσ⟩,false),by simp [actualOldIncidentFace432,not_lt_of_ge hρσ.le]⟩

/-- Count without requiring injection or a nontrivial period:
the true positive face roster is the image of at most six
literal keys. Repeated stored keys on a period-one geometry
can only reduce face count; derivative incidence uniqueness
separately needs 1<n. -/
theorem actualOldIncidentFace_card_le432(e:Link n):
    (actualOldPhysicalDensityHitRoster e).card≤6:=by
  classical
  have he:actualOldPhysicalDensityHitRoster e=
      Finset.univ.image (actualOldIncidentFace432 e):=by
    ext p
    constructor
    · intro hp
      obtain ⟨d,hd⟩:=actualOldIncidentFace_surj432 e p hp
      exact Finset.mem_image.mpr ⟨d,Finset.mem_univ _,hd⟩
    · intro hp
      obtain ⟨d,_,rfl⟩:=Finset.mem_image.mp hp
      exact actualOldIncidentFace_mem432 e d
  rw [he]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_bool]
  have hc:Fintype.card {μ:Fin 4 // μ≠e.2}=3:=by
    fin_cases e.2 <;> decide
  omega

end
end XuGap.ActualMicroscopicRowsU01
