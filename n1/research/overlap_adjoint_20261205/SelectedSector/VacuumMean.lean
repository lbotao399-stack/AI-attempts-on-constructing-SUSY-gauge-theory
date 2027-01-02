import SelectedSector.PureProduct
import SelectedSector.ScalarField

/-! The actual empty compact word evaluates both parities. The
vacuum is annihilated by the two physical charges, so it kills a
dotted exact label before taking any collision finite part. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)} (N : Laws J Z.fields)

theorem Laws.vacuum (f : OriginalRealCompactTest) (hf : (∫ x, f.val x) = 1) (v : N.Space Z) :
    (N.chart Z).mean v =
      ⟪(Z.fields.vacuum:H),((N.fields Z).smear f false v Z.fields.vacuum:H)⟫_ℂ +
      ⟪(Z.fields.vacuum:H),((N.fields Z).smear f true v Z.fields.vacuum:H)⟫_ℂ := by
  change (N.chart Z).point v Z.fields.vacuum Z.fields.vacuum = _
  rw [N.forms,N.read,N.read]
  exact congrArg₂ (· + ·) (vacuum_single Z _ f hf).symm (vacuum_single Z _ f hf).symm

omit [AddCommGroup W] [Module ℂ W] in
theorem dotted_vacuum (Z : ContinuumSector S L (Bool × W)) (i : Fin 2) (p : Bool)
    (X : Module.End ℂ S.resolution.smooth) :
    ⟪(Z.fields.vacuum:H),(Z.fields.susy.dotted i p X Z.fields.vacuum:H)⟫_ℂ = 0 := by
  have h := Z.vacuum_susy i
  have e : ⟪(Z.fields.vacuum:H),(Z.fields.susy.bar i (X Z.fields.vacuum):H)⟫_ℂ = 0 := by
    change ⟪Z.fields.vacuum,Z.fields.susy.bar i (X Z.fields.vacuum)⟫_ℂ = 0
    rw [← Z.fields.susy.adj,h.1,inner_zero_left]
  cases p <;> simp only [Superalgebra.dotted,rotatedAction,LinearMap.smul_apply,
    gradedAction_even,gradedAction_odd,LinearMap.add_apply,LinearMap.sub_apply,
    Module.End.mul_apply,h.2,map_zero,sub_zero,add_zero,Submodule.coe_smul,
    inner_smul_right,e,mul_zero]

theorem Laws.mean_bar (j : Fin 2) (v : N.Space Z) :
    (N.chart Z).mean ((N.fields Z).bar j v) = 0 := by
  let b := narrow (by norm_num : (0:ℝ) < 1) 0
  rw [N.vacuum (probe 0 b) (probe_mass _ _),(N.fields Z).hbar,(N.fields Z).hbar,
    dotted_vacuum,dotted_vacuum,add_zero]

#print axioms XuGap.SelectedSector.Laws.vacuum
#print axioms XuGap.SelectedSector.dotted_vacuum
#print axioms XuGap.SelectedSector.Laws.mean_bar
end XuGap.SelectedSector
