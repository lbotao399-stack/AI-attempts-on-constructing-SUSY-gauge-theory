import B7ActualPhysicalRepairCellComplex432
import OriginalActualRepairScheduleMeasurable851

/-! Literal original occupied Repair §1 right of (118.4):
one true decoded global ξ instruction per lattice and one
original Haar site-frame array. No component-priority
selection. Fixed finite record numerical map Borel directly. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualRepairScheduleMeasurable851
open MeasureTheory Set
noncomputable section
variable {n:ℕ}[NeZero n]{Z:Type}[MeasurableSpace Z]

/-- One actual decoded original global proper color/mark record.
The actual ξ law and complete deterministic geometry decoder
are separate from this numerical evaluation. -/
structure ActualOldRHSRepairInstruction432 where
  Cell:Type
  cells:ActualPhysicalRepairCellComplex432 (n:=n)(Cell:=Cell)
  rank:Cell→ℕ
  net:Cell→List (Site n→SU2)

def actualOldRHSRepairRecordValue432(U:Config n)(gf:Site n→SU2)(a:ℝ)(R:ℕ→ℝ)
    (rec:ActualOldRHSRepairInstruction432 (n:=n)):Config n:=
  gaugeFrame (fun x=>(gf x)⁻¹)
    (actualPhysicalRepairGeneratedReference432 rec.cells rec.rank rec.net R (gaugeFrame gf U) a)

/-- True fixed record path: finite original schedule, exact
record rank and all actual ordered tests, same original gf
conjugation before and after. No weak global chart assumed. -/
theorem actualOldRHSRepairRecordMeasurable432
    (U:Z→Config n)(hU:Measurable U)(gf:Z→Site n→SU2)(hg:Measurable gf)
    (a:ℝ)(R:ℕ→ℝ)(rec:ActualOldRHSRepairInstruction432 (n:=n)):
    Measurable(fun z=>actualOldRHSRepairRecordValue432 (U z) (gf z) a R rec):=by
  have hfg:Measurable(fun z=>gaugeFrame (gf z) (U z)):=
    gaugeFrameJointMeasurable.comp (hg.prod_mk hU)
  have hR:Measurable(fun z=>actualPhysicalRepairGeneratedReference432 rec.cells rec.rank rec.net R
        (gaugeFrame (gf z) (U z)) a):=by
    unfold actualPhysicalRepairGeneratedReference432
    exact (generatedReferenceMeasurable (actualExtendedRepairCellComplex432 rec.cells) a
      (actualExtendedRepairTolerance432 R) (actualExtendedRepairRank432 rec.rank)
      (actualExtendedRepairNet432 rec.net) 5).comp hfg
  have hg':Measurable(fun z x=>(gf z x)⁻¹):=by
    apply measurable_pi_lambda
    intro x
    exact ((measurable_pi_apply x).comp hg).inv
  exact gaugeFrameJointMeasurable.comp (hg'.prod_mk hR)

variable {Rec:Type}[Fintype Rec][DecidableEq Rec]
variable (record:Z→Rec)(decode:Rec→ActualOldRHSRepairInstruction432 (n:=n))
variable (U:Z→Config n)(gf:Z→Site n→SU2)(a:ℝ)(R:ℕ→ℝ)

/-- Direct whole-lattice original physical ξ reference. The
record is the one original sampled complete ξ record, not an
independent per-edge selection; this function does not sample. -/
def actualOldRHSRepairReference432(z:Z):Config n:=
  actualOldRHSRepairRecordValue432 (U z) (gf z) a R (decode (record z))

theorem actualOldRHSRepairReferenceMeasurable432
    (hrecord:∀r:Rec,MeasurableSet {z:Z|record z=r})(hU:Measurable U)(hg:Measurable gf):
    Measurable(actualOldRHSRepairReference432 record decode U gf a R):=by
  intro S hS
  have he:(actualOldRHSRepairReference432 record decode U gf a R) ⁻¹' S=
      ⋃r:Rec,({z:Z|record z=r}∩
        ((fun z=>actualOldRHSRepairRecordValue432 (U z) (gf z) a R (decode r)) ⁻¹' S)):=by
    ext z
    constructor
    · intro hz
      exact Set.mem_iUnion.mpr ⟨record z,rfl,hz⟩
    · intro hz
      obtain ⟨r,hr,hz⟩:=Set.mem_iUnion.mp hz
      simpa [actualOldRHSRepairReference432,hr] using hz
  rw [he]
  apply MeasurableSet.iUnion
  intro r
  exact (hrecord r).inter ((actualOldRHSRepairRecordMeasurable432 U hU gf hg a R (decode r)) hS)

theorem actualOldRHSRepairRecordEdgeMeasurable432
    (hrecord:∀r:Rec,MeasurableSet {z:Z|record z=r})(hU:Measurable U)(hg:Measurable gf)(e:Link n):
    Measurable(fun z=>actualOldRHSRepairReference432 record decode U gf a R z e):=
  (measurable_pi_apply e).comp (actualOldRHSRepairReferenceMeasurable432
    record decode U gf a R hrecord hU hg)

end
end Step17Source.Occupied.Marked
