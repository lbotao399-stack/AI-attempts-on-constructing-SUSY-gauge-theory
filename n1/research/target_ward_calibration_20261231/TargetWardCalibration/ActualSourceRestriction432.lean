import TargetWardCalibration.ActualSeparatedRGSweep432

/-! Actual source restriction is chronological and label-wise.
A connected record with label union inside a subset can use only
inputs inside it. Local subtraction/packing preserves every
label. Therefore proper-pair scalar and residual reads in a
four-word expansion are the literal subword reads in the same
marked run, not independent copies. -/
namespace ChargeCalibration
open scoped BigOperators
noncomputable section

def restrictRecords {n : ℕ} (B : Finset ℕ) (R : List (RootedOutputRecord n)) :
    List (RootedOutputRecord n) :=
  R.filter (fun r => decide (r.labels ⊆ B))

def unionLabels {n : ℕ} (R : List (RootedOutputRecord n)) : Finset ℕ :=
  R.foldr (fun r s => r.labels∪s) ∅

theorem unionLabels_subset {n : ℕ} (B : Finset ℕ) (R : List (RootedOutputRecord n)) :
    unionLabels R ⊆ B ↔ ∀ r ∈ R, r.labels ⊆ B := by
  induction R with
  | nil => simp [unionLabels]
  | cons r R ih =>
    simp only [unionLabels,List.foldr_cons,Finset.union_subset_iff,List.mem_cons,forall_eq_or_imp]
    exact and_congr_right fun _ => ih

theorem restrict_union_inputs {n : ℕ} (B : Finset ℕ) (R : List (RootedOutputRecord n)) :
    unionLabels R ⊆ B ↔ restrictRecords B R=R := by
  rw [unionLabels_subset]
  constructor
  · intro H
    apply List.filter_eq_self.mpr
    intro r hr
    exact decide_eq_true (H r hr)
  · intro H r hr
    have hr' : r∈restrictRecords B R := H.symm ▸ hr
    exact of_decide_eq_true (List.mem_filter.mp hr').2

/-- Exact physical extraction commutes with deleting source labels.
The missing-mask packing record remains attached to the same
source labels, even when its scalar is nonzero. -/
theorem residual_restrict {n : ℕ} (B : Finset ℕ) (R : List (RootedOutputRecord n)) :
    residualRecords (restrictRecords B R) = restrictRecords B (residualRecords R) := by
  classical
  induction R with
  | nil => rfl
  | cons r R ih =>
    by_cases h : r.labels⊆B <;> by_cases hz : r.extracted=0
    · have hf : restrictRecords B (r::R) = r :: restrictRecords B R := by
        simp [restrictRecords,h]
      have hr : residualRecords (r::R) = r :: residualRecords R := by
        simp [residualRecords,hz]
      rw [hf,hr]
      have hres : residualRecords (r :: restrictRecords B R) = r :: residualRecords (restrictRecords B R) := by
        simp [residualRecords,hz]
      have hfil : restrictRecords B (r :: residualRecords R) = r :: restrictRecords B (residualRecords R) := by
        simp [restrictRecords,h]
      rw [hres,hfil,ih]
    · have hf : restrictRecords B (r::R) = r :: restrictRecords B R := by
        simp [restrictRecords,h]
      have hr : residualRecords (r::R) = r.regularRecord :: r.exceptionalRecord :: residualRecords R := by
        simp [residualRecords,hz]
      rw [hf,hr]
      have hres : residualRecords (r :: restrictRecords B R) =
          r.regularRecord :: r.exceptionalRecord :: residualRecords (restrictRecords B R) := by
        simp [residualRecords,hz]
      have hfil : restrictRecords B (r.regularRecord :: r.exceptionalRecord :: residualRecords R) =
          r.regularRecord :: r.exceptionalRecord :: restrictRecords B (residualRecords R) := by
        simp [restrictRecords,RootedOutputRecord.regularRecord,RootedOutputRecord.exceptionalRecord,h]
      rw [hres,hfil,ih]
    · have hf : restrictRecords B (r::R) = restrictRecords B R := by
        simp [restrictRecords,h]
      have hr : residualRecords (r::R) = r :: residualRecords R := by
        simp [residualRecords,hz]
      rw [hf,hr]
      have hfil : restrictRecords B (r :: residualRecords R) = restrictRecords B (residualRecords R) := by
        simp [restrictRecords,h]
      rw [hfil,ih]
    · have hf : restrictRecords B (r::R) = restrictRecords B R := by
        simp [restrictRecords,h]
      have hr : residualRecords (r::R) = r.regularRecord :: r.exceptionalRecord :: residualRecords R := by
        simp [residualRecords,hz]
      rw [hf,hr]
      have hfil : restrictRecords B (r.regularRecord :: r.exceptionalRecord :: residualRecords R) =
          restrictRecords B (residualRecords R) := by
        simp [restrictRecords,RootedOutputRecord.regularRecord,RootedOutputRecord.exceptionalRecord,h]
      rw [hfil,ih]

/-- The finite connected output roster is indexed by actual marked
input records, each contributing the union of its input labels.
The unmarked conditional law does not change on source restriction.
This is the exact (linear plus nonlinear) source-selection clause
of Connected §1, before any scalar extraction. -/
structure SourceNaturalStep {tr : LatticeGap.Trajectory} {i : ℕ}
    (A : SeparatedConnectedSteps tr i) : Prop where
  subset : ∀ s B R, A.integrate s (restrictRecords B R) =
    restrictRecords B (A.integrate s R)

theorem step_restrict {tr : LatticeGap.Trajectory} {i : ℕ}
    (A : SeparatedConnectedSteps tr i) (H : SourceNaturalStep A)
    (s : ℕ) (B : Finset ℕ) (R : List (RootedOutputRecord (tr.size i (s+1)))) :
    A.step s (restrictRecords B R)=restrictRecords B (A.step s R) := by
  rw [SeparatedConnectedSteps.step,H.subset,residual_restrict,← SeparatedConnectedSteps.step]

/-- Full actual backwards sweep commutes with deletion of any subset
of labels, including across changes of the physical torus carrier. -/
theorem sweep_restrict {tr : LatticeGap.Trajectory} {i : ℕ}
    (A : SeparatedConnectedSteps tr i) (H : SourceNaturalStep A)
    (B : Finset ℕ) (s d : ℕ) (R : List (RootedOutputRecord (tr.size i (s+d)))) :
    separatedSweep A s d (restrictRecords B R)=
      restrictRecords B (separatedSweep A s d R) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [separatedSweep,separatedSweep]
    have harg : (by simpa only [show s+1+d=s+(d+1) by omega] using restrictRecords B R :
        List (RootedOutputRecord (tr.size i (s+1+d)))) =
        restrictRecords B (by simpa only [show s+1+d=s+(d+1) by omega] using R) := by
      have htr : ∀ {m₁ m₂ : ℕ} (hm : List (RootedOutputRecord (tr.size i m₁)) =
          List (RootedOutputRecord (tr.size i m₂)))
          (h1 : m₁ = m₂) (X : List (RootedOutputRecord (tr.size i m₂))),
          hm.mpr (restrictRecords B X) = restrictRecords B (hm.mpr X) := by
        rintro m₁ _ hm rfl X
        rfl
      exact htr _ (by omega) R
    rw [harg,ih,step_restrict A H]

/-- Rooted scalar extraction is unchanged for a retained label
set. Scalar roots and physical assignments are literal. -/
theorem rootedScalar_restrict {n : ℕ} (C B : Finset ℕ) (h : B⊆C)
    (R : List (RootedOutputRecord n)) (o : XuGap.ActualFiniteSU2OverlapU01.Site n) :
    rootedScalar (restrictRecords C R) B o=rootedScalar R B o := by
  unfold rootedScalar restrictRecords
  rw [List.filter_filter]
  congr 2
  apply List.filter_congr
  intro r _
  by_cases hr : r.labels=B ∧ r.root=o
  · simp [hr,h]
  · simp [hr]

end
end ChargeCalibration


namespace ChargeCalibration
noncomputable section

/-- One actual linear or nonlinear connected instruction term.
Its input records are literal and its evaluated output may contain
several physical root/support records. Every output receives exactly
the union label, independently of numerical coefficients and masks. -/
structure ConnectedInstruction {n m : ℕ} where
  inputs : List (RootedOutputRecord n)
  out : List (RootedOutputRecord m)
  exact_label : ∀ r∈out, r.labels=unionLabels inputs

def instructionSubset {n m : ℕ} (C : Finset ℕ) (t : ConnectedInstruction (n:=n) (m:=m)) :
    Bool := decide (unionLabels t.inputs⊆C)

theorem instruction_out_restrict {n m : ℕ}
    (C : Finset ℕ) (t : ConnectedInstruction (n:=n) (m:=m)) :
    restrictRecords C t.out=if instructionSubset C t then t.out else [] := by
  classical
  unfold instructionSubset restrictRecords
  have aux : ∀ R : List (RootedOutputRecord m),
      (∀ r∈R, r.labels=unionLabels t.inputs) →
      R.filter (fun r => decide (r.labels⊆C)) =
        if decide (unionLabels t.inputs⊆C) then R else [] := by
    intro R H
    induction R with
    | nil => simp
    | cons r R ih =>
      have hr := H r (by simp)
      have ht : ∀ r∈R, r.labels=unionLabels t.inputs := fun x hx => H x (by simp [hx])
      by_cases h : unionLabels t.inputs⊆C
      · simp [hr,h,ih ht]
      · simp [hr,h,ih ht]
  exact aux t.out t.exact_label

/-- Finite output roster restriction can be performed before
computing every discarded actual instruction, linear and nonlinear.
No parity, expectation, or continuum equality is used here. -/
theorem instruction_roster_restrict {n m : ℕ}
    (C : Finset ℕ) (T : List (ConnectedInstruction (n:=n) (m:=m))) :
    restrictRecords C (T.flatMap ConnectedInstruction.out) =
      (T.filter (instructionSubset C)).flatMap ConnectedInstruction.out := by
  classical
  induction T with
  | nil => rfl
  | cons t T ih =>
    have hsplit : restrictRecords C (t.out ++ T.flatMap ConnectedInstruction.out) =
        restrictRecords C t.out ++ restrictRecords C (T.flatMap ConnectedInstruction.out) :=
      List.filter_append _ _
    rw [List.flatMap_cons,hsplit,instruction_out_restrict,ih]
    cases h : instructionSubset C t <;> simp [h]

end
end ChargeCalibration

