import GeneratedRatios.Radial

/-! Both carried components and the literal signed truncation matrices, including the full complement. -/
namespace XuGap.GeneratedRatios
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix ActualSixPhysicalRows851 ActualEnergyOccurrence851
variable {Z F B C K : Type} [MeasurableSpace Z] {D : Z → Rows F B C K}

theorem Inputs.fineBase (p : Inputs D) (i : F) : Measurable fun z => fineBase (D z) i :=
  (clip p.cd p.bf p.t (p.r i)).add (Measurable.ite (p.mask i)
    ((Finset.measurable_sum _ fun k _ => (p.fine (i,1,k)).pow_const 2).div_const _) measurable_const)

theorem Inputs.coarseBase (p : Inputs D) (i : C) : Measurable fun z => coarseBase (D z) i :=
  (clip p.cdc p.bc p.tc (p.rc i)).add (Measurable.ite (p.maskc i)
    ((Finset.measurable_sum _ fun k _ => (p.coarse (i,1,k)).pow_const 2).div_const _) measurable_const)

theorem Inputs.all (p : Inputs D) (i : InputRow F B) : Measurable fun z => eAll (D z) i := by
  cases i with
  | inl i => exact p.fine i
  | inr i => exact p.noise i

variable [Fintype C]

theorem Inputs.pull (p : Inputs D) (i : InputRow F B) : Measurable fun z => pull (D z) i :=
  Finset.measurable_sum _ fun k _ => (p.M i k).mul (p.carry k)

theorem Inputs.compl (p : Inputs D) (i : K) : Measurable fun z => compl (D z) i :=
  Finset.measurable_sum _ fun k _ => (p.N i k).mul (p.carry k)

variable [Fintype F] [Fintype B] [Fintype K] [DecidableEq C]

omit [Fintype C] in
theorem Inputs.defect (p : Inputs D) (i j : CC C) :
    Measurable fun z => defectMatrix (D z) i j := by
  simp only [defectMatrix,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply]
  exact (measurable_const.sub (Finset.measurable_sum _ fun k _ => (p.M k i).mul (p.M k j))).sub
    (Finset.measurable_sum _ fun k _ => (p.N k i).mul (p.N k j))

end
end XuGap.GeneratedRatios
#print axioms XuGap.GeneratedRatios.Inputs.fineBase
#print axioms XuGap.GeneratedRatios.Inputs.coarseBase
#print axioms XuGap.GeneratedRatios.Inputs.all
#print axioms XuGap.GeneratedRatios.Inputs.pull
#print axioms XuGap.GeneratedRatios.Inputs.compl
#print axioms XuGap.GeneratedRatios.Inputs.defect
