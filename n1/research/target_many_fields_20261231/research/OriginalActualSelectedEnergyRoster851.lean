import OriginalActualFullIncidentNativeCombined432
import OriginalActualInnerUnionReserve851
import Mathlib.Tactic

/-! Genuine original energy query list contains the six raw anchored
rows and ONLY selected affine/mean occurrences. Inactive zero rows
are added solely as algebraic identity factors AFTER this registration,
never as new physical labels, reads, support or occupied tests. -/
namespace XuGap.ActualSelectedEnergyRoster851
open ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyExponential851
 NativeSchwartz ActualInnerUnionReserve851 ActualInnerOwnerRefinement851 ActualSeedOwnerCardinality851
open scoped BigOperators
noncomputable section
variable {X Seed F B C K A H:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype A][Fintype H]
  [DecidableEq C][PseudoMetricSpace X][Fintype X][Fintype Seed]

def physicalEnergyLive (selected:H→A→Bool)(l:EnergyRow H F B C K A):Bool:=
  match l.2 with
  | .inl _=>true
  | .inr (.inl a)=>selected l.1 a
  | .inr (.inr a)=>selected l.1 a

abbrev LiveEnergy (selected:H→A→Bool):Type:=
  {l:EnergyRow H F B C K A//physicalEnergyLive selected l=true}

def liveEnergyKind (selected:H→A→Bool)(l:LiveEnergy (F:=F) (B:=B) (C:=C) (K:=K) selected):OriginalShortMandatoryKind851:=
  match l.val.2 with
  | .inl _=>.residualAction
  | .inr _=>.affineRow

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [Fintype A] [Fintype H] [DecidableEq C] [PseudoMetricSpace X] [Fintype X] [Fintype Seed] in
theorem liveEnergyRadius (selected:H→A→Bool)(a:LiveEnergy (F:=F) (B:=B) (C:=C) (K:=K) selected):
    (liveEnergyKind selected a).radius=200:=by
  rcases a with ⟨⟨h,p⟩,ha⟩
  cases p <;> rfl

def nativeFullH200Mask (sites:Seed→Finset X)(r:ℝ)(C0:originalFullSeedComponent851 sites r)(x:X):Bool:=
  ownerH200 sites (fun s=>by classical exact decide (originalFullSeedOwner851 sites r s=C0)) dist r x

theorem actualInnerInsideH200 (sites:Seed→Finset X)(r:ℝ)(hr:0≤r)
    (C0:originalFullSeedComponent851 sites r)(x:X)
    (hI:actualInnerUnionMask sites r C0 x=true):nativeFullH200Mask sites r C0 x=true:=by
  classical
  obtain ⟨A,hA,hx⟩:=(actualInnerUnionMem sites r C0 x).mp hI
  obtain ⟨s,hs,y,hy,hd⟩:=(actualInnerMaskMem sites r A x).mp hx
  obtain ⟨t,ht,htA⟩:=Finset.mem_image.mp hA
  have hst:originalFullSeedOwner851 sites r s=originalFullSeedOwner851 sites r t:=
    actualInnerSameFull sites r hr s t (hs.trans htA.symm)
  have hsC:=hst.trans ((nativeOwnerMembership sites r C0 t).mp ht)
  simp only [nativeFullH200Mask,ownerH200,decide_eq_true_eq]
  exact ⟨s,hsC,y,hy,by linarith⟩

def physicalOwnerEnergyRows (own:X→Bool)(anchor:EnergyRow H F B C K A→X)(selected:H→A→Bool):Finset (EnergyRow H F B C K A):=
  (ownerRows own anchor).filter (fun l=>physicalEnergyLive selected l=true)

omit [Fintype A] [Fintype H] [PseudoMetricSpace X] [Fintype X] [Fintype Seed] in
theorem inactiveEnergyZero (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)
    (l:EnergyRow H F B C K A)(h:physicalEnergyLive selected l≠true):
    energyValue D w selected cur mean l=0:=by
  rcases l with ⟨h0,l⟩
  rcases l with p|a|a
  · simp [physicalEnergyLive] at h
  · have hh:selected h0 a=false:=by simpa [physicalEnergyLive] using h
    simp [energyValue,hh]
  · have hh:selected h0 a=false:=by simpa [physicalEnergyLive] using h
    simp [energyValue,hh]

omit [PseudoMetricSpace X] [Fintype X] [Fintype Seed] in
theorem actualSelectedEnergyProduct (own:X→Bool)(anchor:EnergyRow H F B C K A→X)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ):
    (∏ e∈physicalOwnerEnergyRows own anchor selected,Complex.exp (-β*(energyValue D w selected cur mean e:ℂ)))=
      ∏ e∈ownerRows own anchor,Complex.exp (-β*(energyValue D w selected cur mean e:ℂ)):=by
  classical
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro e he hn
  have hh:physicalEnergyLive selected e≠true:=fun h=>hn (Finset.mem_filter.mpr ⟨he,h⟩)
  rw [inactiveEnergyZero D w selected cur mean e hh]
  simp

omit [DecidableEq C] in
theorem actualOriginalSelectedEnergyRoster (sites:Seed→Finset X)(r:ℝ)(C0:originalFullSeedComponent851 sites r)
    (anchor:EnergyRow H F B C K A→X)(selected:H→A→Bool):
    letI:DecidableEq (LiveEnergy (F:=F) (B:=B) (C:=C) (K:=K) selected):=Classical.decEq _
    let e:LiveEnergy (F:=F) (B:=B) (C:=C) (K:=K) selected↪EnergyRow H F B C K A :=
      ⟨Subtype.val,Subtype.val_injective⟩
    (originalFullMandatoryQueries851 sites r (liveEnergyKind (F:=F) (B:=B) (C:=C) (K:=K) selected)
      (fun l=>{anchor l.val}) C0).map e=physicalOwnerEnergyRows (nativeFullH200Mask sites r C0) anchor selected:=by
  classical
  ext l
  constructor
  · intro h
    obtain ⟨a,ha,he⟩:=Finset.mem_map.mp h
    change a.val=l at he
    subst l
    apply Finset.mem_filter.mpr
    refine ⟨?_,a.property⟩
    obtain ⟨s,hs,hn⟩:=(originalFullMandatoryQueryMem851 sites r _ _ C0 a).mp ha
    obtain ⟨p,hp,y,hy,hd⟩:=hn
    have hp':p=anchor a.val:=by simpa using hp
    subst p
    have hk:=liveEnergyRadius selected a
    rw [hk] at hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      simp only [nativeFullH200Mask,ownerH200,decide_eq_true_eq]
      exact ⟨s,hs,y,hy,hd⟩⟩
  · intro h
    obtain ⟨ho,hl⟩:=Finset.mem_filter.mp h
    let a:LiveEnergy (F:=F) (B:=B) (C:=C) (K:=K) selected:=⟨l,hl⟩
    apply Finset.mem_map.mpr
    refine ⟨a,?_,rfl⟩
    apply (originalFullMandatoryQueryMem851 sites r _ _ C0 a).mpr
    have hm: nativeFullH200Mask sites r C0 (anchor l)=true:=(Finset.mem_filter.mp ho).2
    simp only [nativeFullH200Mask,ownerH200,decide_eq_true_eq] at hm
    obtain ⟨s,hs,y,hy,hd⟩:=hm
    have hk:=liveEnergyRadius selected a
    exact ⟨s,hs,anchor l,Finset.mem_singleton_self _,y,hy,by simpa [hk] using hd⟩

end
end XuGap.ActualSelectedEnergyRoster851
#print axioms XuGap.ActualSelectedEnergyRoster851.inactiveEnergyZero
#print axioms XuGap.ActualSelectedEnergyRoster851.actualSelectedEnergyProduct
#print axioms XuGap.ActualSelectedEnergyRoster851.actualOriginalSelectedEnergyRoster
#print axioms XuGap.ActualSelectedEnergyRoster851.actualInnerInsideH200
#print axioms XuGap.ActualSelectedEnergyRoster851.liveEnergyRadius
