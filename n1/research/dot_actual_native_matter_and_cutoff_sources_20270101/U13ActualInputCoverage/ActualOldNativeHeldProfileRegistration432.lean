import ActualOldNativeInstalledOwnerProfilePhysical432
import ActualOldNativeHeldTreeOneUnified432

/-! Original §10.3, §11.1 physical profile read source on the true
held field. Input Bad(U) uses fine physical plaquette incidence,
coverage is union of selected K original supports (not the output
Bad(V)), and chart/Haar reads use the actual held affine-coordinate
three-color norm on actual regular active links. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualGeneratedAffineMask851 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

def actualOldNativeFineFlagVertices432(p:RegisteredFace N.val):Finset (Site N.val):=
  {p.1,advance p.1 (orderedFaceAxis p.2 0),advance p.1 (orderedFaceAxis p.2 1),
    advance (advance p.1 (orderedFaceAxis p.2 0)) (orderedFaceAxis p.2 1)}
def actualOldNativeFineBad432(U:Config N.val)(t:ℝ)(x:Site N.val):Bool:=by
  classical exact decide (∃p:RegisteredFace N.val,x∈actualOldNativeFineFlagVertices432 p∧
    t<chord (plaquetteGroup U p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1)))

def actualOldNativeInputCovered432 {K:Type}(selected:Finset K)(Xsupport:K→Finset (Site N.val))(x:Site N.val):Bool:=by
  classical exact decide (∃k∈selected,x∈Xsupport k)
theorem actualOldNativeInputCoveredMem432 {K:Type}(selected:Finset K)(Xsupport:K→Finset (Site N.val))(x:Site N.val):
    actualOldNativeInputCovered432 selected Xsupport x=true↔∃k∈selected,x∈Xsupport k:=by
  classical simp [actualOldNativeInputCovered432]

def actualOldNativeFineFlagSet432(U:Config N.val)(t:ℝ):Finset (Site N.val):=
  Finset.univ.filter (fun x=>actualOldNativeFineBad432 U t x=true)
theorem actualOldNativeFineFlagSetMem432(U:Config N.val)(t:ℝ)(x:Site N.val):
    x∈actualOldNativeFineFlagSet432 U t↔actualOldNativeFineBad432 U t x=true:=by
  classical simp [actualOldNativeFineFlagSet432]

/-- The q_x numerical value is zero only at an actual uncovered
input flag; covered test labels are still true reads in the full
support, though their numerical q_x product entry is one. -/
theorem actualOldNativeCoverageProfileExact432 {K:Type}(selected:Finset K)(Xsupport:K→Finset (Site N.val))
    (U:Config N.val)(t:ℝ)(x:Site N.val):
    (if actualOldNativeInputCovered432 selected Xsupport x then (1:ℂ)
      else if actualOldNativeFineBad432 U t x then 0 else 1)≠0↔
      x∈actualOldNativeFineFlagSet432 U t→∃k∈selected,x∈Xsupport k:=by
  classical
  rw [actualOldNativeFineFlagSetMem432,←actualOldNativeInputCoveredMem432]
  cases hc:actualOldNativeInputCovered432 selected Xsupport x <;>
    cases hb:actualOldNativeFineBad432 U t x <;> simp

variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (tag:Site M.val→FrameOrder)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "tree" => actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "IH" => ActualOldOrdinaryActiveCol432 N M step.L sites r tree
local instance : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r
    (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)):=Classical.decEq _
variable (A:XuGap.Sprint19.Rows (Link N.val×Fin 3) R)(g:ℝ)
variable (z:ActualOldOrdinaryActiveCol432 N M step.L sites r
    (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)
def actualOldNativeCanonicalHeldProfileRadius432(e:Link N.val):ℝ:=
  Real.sqrt (∑c:Fin 3,(actualHeldCoordinate (actualOldOrdinaryNativeWindows432 N M step.L sites r tree) A g z (e,c))^2)

theorem actualOldNativeCanonicalHeldProfileRadiusNonneg432(e:Link N.val):
    0≤actualOldNativeCanonicalHeldProfileRadius432 step hNM tag sites r A g z e:=Real.sqrt_nonneg _

theorem actualOldNativeCanonicalHeldProfileRadiusSq432(e:Link N.val):
    (actualOldNativeCanonicalHeldProfileRadius432 step hNM tag sites r A g z e)^2=
      ∑c:Fin 3,(actualHeldCoordinate (actualOldOrdinaryNativeWindows432 N M step.L sites r tree) A g z (e,c))^2:=by
  unfold actualOldNativeCanonicalHeldProfileRadius432
  exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))

variable (W:Config M.val)(UF:Config N.val)
theorem actualOldNativeCanonicalHeldProfileFieldActive432(e:Link N.val)
    (hAct:actualActiveLink sites step.L r tree e=true):
    actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites r A W UF g z e=
      actualFrameExpGroup (fun c=>actualHeldCoordinate (actualOldOrdinaryNativeWindows432 N M step.L sites r tree) A g z (e,c))*
        XuGap.ActualReplicaPlaquette851.centeredReplica step.L W e:=by
  have hf:actualFrozenLink sites step.L r tree e=false:=by
    simp [actualActiveLink,Bool.and_eq_true] at hAct
    exact hAct.2
  simp [actualOldNativeCanonicalHeldRaw432,actualHeldNativeField,hf]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInputCoveredMem432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCoverageProfileExact432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldProfileRadiusSq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldProfileFieldActive432
