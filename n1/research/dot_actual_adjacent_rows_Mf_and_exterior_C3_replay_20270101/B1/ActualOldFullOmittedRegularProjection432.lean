import ActualOldFullRegularCompleteTupleSum432

/-! Exact original actual flagged X-union omission criterion
is preserved under completed local activity fiber compression
with the same physical chosen flagged image and D filter.
No assertion arbitrary actual flagged F is admissible or that
multiple original flag owners may be merged. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators
noncomputable section
variable {Site ExtLabel Out Label Label':Type}[DecidableEq Site]
  [LinearOrder ExtLabel][Fintype ExtLabel][LinearOrder Out][Fintype Out]
  [Fintype Label][DecidableEq Label][Fintype Label'][DecidableEq Label']
local notation "Activity"=>ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=ExtLabel)(Out:=Out)
variable (Γ:Label→Activity)(Δ:Label'→Activity)
variable (p:Label→Label')
variable (hX:∀l,(Γ l).X=(Δ(p l)).X)(hD:∀l,(Γ l).D=(Δ(p l)).D)
local notation "G0"=>actualFullActivityShape Γ
local notation "G1"=>actualFullActivityShape Δ
variable (F:Finset Label)(F':Finset Label')(hF:F.image p=F')

theorem actualOldFullFlaggedRosterImage432:
    (actualSelectedFlaggedRoster G0 F).image p=actualSelectedFlaggedRoster G1 F':=by
  classical
  ext j
  constructor
  · intro hj
    obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hj
    obtain ⟨hlF,hlD⟩:=Finset.mem_filter.mp hl
    apply Finset.mem_filter.mpr
    refine ⟨hF ▸ Finset.mem_image.mpr ⟨l,hlF,rfl⟩,?_⟩
    simpa [actualFullActivityShape,hD] using hlD
  · intro hj
    obtain ⟨hjF,hjD⟩:=Finset.mem_filter.mp hj
    obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp (hF.symm ▸ hjF)
    exact Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,
      by simpa [actualFullActivityShape,hD] using hjD⟩,rfl⟩

theorem actualOldFullOmittedRegularProjection432 {H:ℕ}(a:ActualFullRegularTuple Γ H):
    a∈actualFullOmittedRegular Γ F↔
      actualOldRegularTupleProjection432 G0 G1 p hD a∈actualFullOmittedRegular Δ F':=by
  classical
  unfold actualFullOmittedRegular excludedLabels
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [show actualFullRegularRootedSupport Γ a=
    actualFullRegularRootedSupport Δ (actualOldRegularTupleProjection432 G0 G1 p hD a) from
      actualOldRegularTupleProjectionSupport432 G0 G1 p hX hD a]
  have hImg:=actualOldFullFlaggedRosterImage432 Γ Δ p hD F F' hF
  constructor
  · rintro ⟨f,hf⟩
    have hf':p f.val∈actualSelectedFlaggedRoster G1 F':=
      hImg ▸ Finset.mem_image.mpr ⟨f.val,f.property,rfl⟩
    exact ⟨⟨p f.val,hf'⟩,by simpa [hX] using hf⟩
  · rintro ⟨f,hf⟩
    obtain ⟨l,hl,he⟩:=Finset.mem_image.mp (hImg.symm ▸ f.property)
    refine ⟨⟨l,hl⟩,?_⟩
    simpa [hX,he] using hf

end
end Step17Source.Occupied.Marked
