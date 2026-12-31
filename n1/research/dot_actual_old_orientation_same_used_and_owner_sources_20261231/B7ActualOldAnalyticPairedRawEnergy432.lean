import B7ActualOldAnalyticShortSixRow432
import B7ActualOldAnalyticMinQ432
import B7ActualOldChronologicalOneUsedOwnerValues432

/-! Actual original old short gauge exponent grouping. The fine
or noise parent row retains all matching selected affine
subtractions BEFORE Mayer, raw channel weight once (weighted
affine amplitudes already include sqrt). Positive mean square
is its own actual row. Literal short analytic raw replacement
uses minimizing Q germ from same actual original physical
Input/Rows. Outer profile multiplies the GROUPED exponent,
before the original signed Taylor split. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualGeneratedMandatorySplit851 XuGap.NativeSchwartz
open scoped BigOperators Matrix
variable {F B C K H:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [Fintype H][DecidableEq C]
variable (D:H→Rows F B C K)(w:H→ℝ)(selected:H→InputRow F B→Bool)
variable (cur mean:H→InputRow F B→ℝ)

def actualOldAffineNegValue432(h:H)(a:InputRow F B):ℝ:=
  if selected h a then -(cur h a)^2/2 else 0

/-- The actual grouped regular row, before any |.| bound. Fine
and noise parent residual powers cancel against their OWN
complete selected affine rows, not an independent approximation. -/
def actualOldAnalyticPairedRawEnergy432(h:H):RawRow F B C K→ℝ
  | .inl p=>w h*actualOldAnalyticRawValue432 (D h) (.inl p)+
      ∑i:Fin 2,∑c:Fin 3,actualOldAffineNegValue432 selected cur h (.inl (p,i,c))
  | .inr (.inl b)=>w h*actualOldAnalyticRawValue432 (D h) (.inr (.inl b))+
      ∑c:Fin 3,actualOldAffineNegValue432 selected cur h (.inr (b,c))
  | .inr (.inr q)=>w h*actualOldAnalyticRawValue432 (D h) (.inr (.inr q))

def actualOldAnalyticMeanEnergy432(h:H)(a:InputRow F B):ℝ:=
  if selected h a then (mean h a)^2/2 else 0

/-- Same exact literal group with original raw physical
energy values; used for algebraic equality before the short
analytic extension. No new optional per-affine factors. -/
def actualOldPhysicalPairedRawEnergy432(h:H):RawRow F B C K→ℝ
  | .inl p=>w h*rawValue (D h) (.inl p)+
      ∑i:Fin 2,∑c:Fin 3,actualOldAffineNegValue432 selected cur h (.inl (p,i,c))
  | .inr (.inl b)=>w h*rawValue (D h) (.inr (.inl b))+
      ∑c:Fin 3,actualOldAffineNegValue432 selected cur h (.inr (b,c))
  | .inr (.inr q)=>w h*rawValue (D h) (.inr (.inr q))

theorem actualOldAnalyticPairedRawExact432(h:H)(p:RawRow F B C K)
    (he:actualOldAnalyticRawValue432 (D h) p=rawValue (D h) p):
    actualOldAnalyticPairedRawEnergy432 D w selected cur h p=
      actualOldPhysicalPairedRawEnergy432 D w selected cur h p:=by
  rcases p with p|b|q
  · simp [actualOldAnalyticPairedRawEnergy432,actualOldPhysicalPairedRawEnergy432,he]
  · simp [actualOldAnalyticPairedRawEnergy432,actualOldPhysicalPairedRawEnergy432,he]
  · simp [actualOldAnalyticPairedRawEnergy432,actualOldPhysicalPairedRawEnergy432,he]

/-- Exact total original scalar energy split. This identity is
on actual signed rows before forming optional exponent labels.
Original mandatory/optional partition follows common physical
parent anchors (fine/noise), so grouping cannot move across
a required-B boundary. -/
theorem actualOldPhysicalPairedRawSumExact432(h:H):
    (∑p:RawRow F B C K,actualOldPhysicalPairedRawEnergy432 D w selected cur h p)+
      (∑a:InputRow F B,actualOldAnalyticMeanEnergy432 selected mean h a)=
      ∑p:RawRow F B C K⊕(InputRow F B⊕InputRow F B),
        energyValue D w selected cur mean (h,p):=by
  simp only [Fintype.sum_sum_type,actualOldPhysicalPairedRawEnergy432,
    actualOldAffineNegValue432,actualOldAnalyticMeanEnergy432,energyValue]
  simp only [Finset.sum_add_distrib,Fintype.sum_prod_type]
  ring

def actualOldShortAnalyticGroupedExponent432
    (β:ℂ)(outer:ℝ)(h:H)(p:RawRow F B C K):ℂ:=
  -β*(outer:ℂ)*(actualOldAnalyticPairedRawEnergy432 D w selected cur h p:ℂ)

def actualOldShortAnalyticMeanExponent432
    (β:ℂ)(outer:ℝ)(h:H)(a:InputRow F B):ℂ:=
  -β*(outer:ℂ)*(actualOldAnalyticMeanEnergy432 selected mean h a:ℂ)


section Roster
open XuGap.ActualSelectedEnergyRoster851
  XuGap.ActualOwnerNativeAnchorAffineBind851
variable {X Seed:Type}[PseudoMetricSpace X][Fintype X][Fintype Seed]
variable (sites:Seed→Finset X)(r:ℝ)
variable (fine:H→F→X)(noise:H→B→X)(coarse:H→C→X)(compl:H→K→X)

def actualOldAnalyticOutsideH200432(x:X):Prop:=
  ¬∃s:Seed,∃y∈sites s,dist x y≤200*r

/-- Exact equivalence for every live original raw/affine energy
ticket: original h200 query union, not current Γ owner subset.
Actual raw/affine matched rows share the same physical anchor
before forming their grouped optional exponent. -/
theorem actualOldAnalyticEnergyOutsideExact432
    (e:LiveEnergy (F:=F)(B:=B)(C:=C)(K:=K) selected):
    e∉originalFullMandatoryAll851 sites r (liveEnergyKind selected)
      (fun l=>{energyAnchor fine noise coarse compl
        (fun h=>physicalAffineAnchor (fine h) (noise h)) l.val})↔
    actualOldAnalyticOutsideH200432 sites r
      (energyAnchor fine noise coarse compl
        (fun h=>physicalAffineAnchor (fine h) (noise h)) e.val):=by
  classical
  simp [originalFullMandatoryAll851,originalFullMandatoryNear851,
    actualOldAnalyticOutsideH200432,liveEnergyRadius]

def actualOldAnalyticOptionalRawRoster432:Finset (H×RawRow F B C K):=by
  classical
  exact Finset.univ.filter fun hq=>actualOldAnalyticOutsideH200432 sites r
    (rawAnchor (fine hq.1) (noise hq.1) (coarse hq.1) (compl hq.1) hq.2)

def actualOldAnalyticOptionalMeanRoster432:Finset (H×InputRow F B):=by
  classical
  exact Finset.univ.filter fun ha=>selected ha.1 ha.2=true∧
    actualOldAnalyticOutsideH200432 sites r
      (physicalAffineAnchor (fine ha.1) (noise ha.1) ha.2)

theorem actualOldAnalyticFineGroupingSameAnchor432(h:H)(p:F)(i:Fin 2)(c:Fin 3):
    energyAnchor fine noise coarse compl (fun h=>physicalAffineAnchor (fine h) (noise h))
      (h,.inl (.inl p))=
    energyAnchor fine noise coarse compl (fun h=>physicalAffineAnchor (fine h) (noise h))
      (h,.inr (.inl (.inl (p,i,c)))):=rfl

theorem actualOldAnalyticNoiseGroupingSameAnchor432(h:H)(b:B)(c:Fin 3):
    energyAnchor fine noise coarse compl (fun h=>physicalAffineAnchor (fine h) (noise h))
      (h,.inl (.inr (.inl b)))=
    energyAnchor fine noise coarse compl (fun h=>physicalAffineAnchor (fine h) (noise h))
      (h,.inr (.inl (.inr (b,c)))):=rfl

end Roster

end Step17Source.Occupied.Marked
