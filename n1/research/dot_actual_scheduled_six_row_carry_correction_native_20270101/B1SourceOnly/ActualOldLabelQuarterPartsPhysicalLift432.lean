import ActualOldPhysicalPolynomialBranchCharge432
import WeightTurn.Windows
import WeightTurn.Lift

/-! Exact original LatticeCharacter quarter action, restricted to
the actual finite homogeneous dimension window. The four character
projectors are on the *input label*, not on a fitted output or
chronological coefficient. Their sum is the unchanged input. -/
noncomputable section
open scoped BigOperators
open LatticeGap LatticeDag LatticeDag.Symmetry LatticeCharacter
namespace WeightTurn

def actualOldLabelQuarterPart432(q:ZMod 4)(v:Label):Label:=
  (1/4:ℂ) • (v+
    OrderedIndex.actualOldQuarterCharacter432 (-q) • lQuarter v+
    OrderedIndex.actualOldQuarterCharacter432 (-q*2) • lQuarter (lQuarter v)+
    OrderedIndex.actualOldQuarterCharacter432 (-q*3) • lQuarter (lQuarter (lQuarter v)))

theorem actualOldLabelQuarterPartDim432(q:ZMod 4)(v:Label)(d:ℕ)(h:v∈Label.dim d):
    actualOldLabelQuarterPart432 q v∈Label.dim d:=by
  unfold actualOldLabelQuarterPart432
  apply Submodule.smul_mem
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · exact Submodule.add_mem _ h (Submodule.smul_mem _ _ (lQuarter_dim d v h))
    · exact Submodule.smul_mem _ _ (lQuarter_dim d _ (lQuarter_dim d v h))
  · exact Submodule.smul_mem _ _ (lQuarter_dim d _ (lQuarter_dim d _ (lQuarter_dim d v h)))

theorem actualOldLabelQuarterPartEigen432(q:ZMod 4)(v:Label):
    lQuarter (actualOldLabelQuarterPart432 q v)=
      OrderedIndex.actualOldQuarterCharacter432 q • actualOldLabelQuarterPart432 q v:=by
  unfold actualOldLabelQuarterPart432
  simp only [map_smul,map_add,lQuarter_four,smul_add,smul_smul]
  fin_cases q <;> norm_num [OrderedIndex.actualOldQuarterCharacter432,Complex.I_sq,pow_succ] <;> module

theorem actualOldLabelQuarterPartsSum432(v:Label):
    ∑q:ZMod 4,actualOldLabelQuarterPart432 q v=v:=by
  -- finite four character expansion of the unchanged input
  rw [show (Finset.univ:Finset (ZMod 4))={0,1,2,3} by decide]
  simp [actualOldLabelQuarterPart432,OrderedIndex.actualOldQuarterCharacter432,
    Complex.I_sq,pow_succ,Finset.sum_insert,smul_add,smul_smul] <;> module

theorem actualOldLiftedLabelQuarterPart432
    {lift:Label→ₗ[ℂ]Raw}(b:Lift lift)(q:ZMod 4)(v:Label):
    rawQuarter (lift (actualOldLabelQuarterPart432 q v))=
      OrderedIndex.actualOldQuarterCharacter432 q • lift (actualOldLabelQuarterPart432 q v):=by
  rw [←b.phase,actualOldLabelQuarterPartEigen432,map_smul]

/-- The complete actual array's charge is proved on each actual
input eigenlabel. Recombine those inputs by linearity; the
chronological array itself is never projected to repair it. -/
theorem actualOldLabelArrayQuarterFromEigen432 {A:Type*}[AddCommGroup A][Module ℂ A]
    (d:ℕ)(F:Label→ₗ[ℂ]A)(Q:A→ₗ[ℂ]A)
    (hEigen:∀v∈Label.dim d,∀q:ZMod 4,
      lQuarter v=OrderedIndex.actualOldQuarterCharacter432 q • v→
      Q (F v)=OrderedIndex.actualOldQuarterCharacter432 q • F v)
    (v:Label)(hv:v∈Label.dim d):
    F (lQuarter v)=Q (F v):=by
  nth_rw 1 [←actualOldLabelQuarterPartsSum432 v]
  rw [←actualOldLabelQuarterPartsSum432 v]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hp:=actualOldLabelQuarterPartDim432 q v d hv
  have he:=actualOldLabelQuarterPartEigen432 q v
  rw [he,map_smul,hEigen _ hp q he]

/-- Physical columns are only used through their finite target
window; all higher input labels are truncated by the original
simultaneously invariant window before applying their source. -/
theorem actualOldWindowArrayQuarter432 {A:Type*}[AddCommGroup A][Module ℂ A]
    (d:ℕ)(F:Label→ₗ[ℂ]A)(Q:A→ₗ[ℂ]A)
    (h:∀v∈Label.dim d,F (lQuarter v)=Q (F v))(v:Label):
    F (window d (lQuarter v))=Q (F (window d v)):=by
  rw [window_phase]
  exact h _ (window_dim d v)

end WeightTurn
