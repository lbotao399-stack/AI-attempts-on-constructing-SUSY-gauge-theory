import SelectedSector.MeanPrimitive
import SelectedSector.Direction
import SelectedSector.Statistics
import XuGap.CommonCollision

/-! Rotate the physical image of the neutral mean to the reference
dotted component, with the inverse descent phase on the primitive.
The actual label of the mean itself is unchanged. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1800000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
variable (N : Laws J Z.fields) (O : Orbit J M B)
variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} (P : Periodic A ξ ξP) (R : Extraction)
variable (I : Labels b q bar)

omit [AddCommGroup W] [Module ℂ W] in
theorem turn_to_one (B : SpinKinematics Z.action) (j : Fin 2) :
    ∃ g, B.matrix g (spinUnit j) = spinUnit 1 := by
  have h (i : Fin 2) : spinUnit i ≠ 0 := by
    intro e
    have a := congrFun e i
    simp [spinUnit] at a
  obtain ⟨g,hg⟩ := first B _ (h 1)
  obtain ⟨k,hk⟩ := first B _ (h j)
  refine ⟨g*k⁻¹,?_⟩
  rw [←hk,map_mul,Module.End.mul_apply,←Module.End.mul_apply (B.matrix k⁻¹),
    ←map_mul,inv_mul_cancel,map_one,Module.End.one_apply,hg]

omit [MeasurableSpace L] in
theorem Laws.unit_read : N.equiv Z (N.unit Z) = J.π false J.one :=
  N.at_read Z false J.one

/-- Euclidean scalar classes register as Lorentz scalars on the
actual label space. This concerns the whole neutral subspace. -/
def NeutralAction (M : Motion Z) (I : Labels b q bar) (neutral : Submodule ℂ E) : Prop :=
  ∀ x ∈ neutral, ∀ g, M.a g (I.now x) = I.now x

def Periodic.root (M : Motion Z) (B : SpinKinematics Z.action) : W :=
  descentPhase⁻¹ • M.a (turn_to_one B I.j).choose (I.earlier (P.primitive R))

include O in
theorem Periodic.image (h : NeutralAction M I neutral) :
    descentPhase • bar 1 (P.root R I M B) = I.now (P.coefficient R) := by
  let g := (turn_to_one B I.j).choose
  have hg : B.matrix g (spinUnit I.j) = spinUnit 1 := (turn_to_one B I.j).choose_spec
  have e := M.basis B O.dotted g I.j (I.earlier (P.primitive R))
  rw [hg,spinUnit_real,show spinEval (spinUnit 1) bar = bar 1 from spinColumn_unit bar 1,
    ←I.first,P.chosen,h _ (P.in_neutral R)] at e
  have hd : descentPhase ≠ 0 := Complex.exp_ne_zero _
  rw [Periodic.root,map_smul,smul_inv_smul₀ hd]
  exact e.symm

def Periodic.preimage {M : Motion Z} {B : SpinKinematics Z.action} (_O : Orbit J M B) :
    N.Space Z := (N.equiv Z).symm (P.root R I M B)

def Periodic.mean : N.Space Z := (N.equiv Z).symm (I.now (P.coefficient R))

theorem Periodic.q_read (h : NeutralAction M I neutral) :
    (N.fields Z).bar 1 (P.preimage N R I O) = P.mean N R I := by
  apply (N.equiv Z).injective
  rw [N.bar_read,Periodic.preimage,LinearEquiv.apply_symm_apply,P.image O R I h,
    Periodic.mean,LinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℂ V] in
theorem Periodic.scalar_act (h : NeutralAction M I neutral) (g : L) :
    (O.multiplet N).act g (P.mean N R I) = P.mean N R I := by
  change M.act N g (P.mean N R I) = _
  apply (N.equiv Z).injective
  rw [M.pushed,Periodic.mean,LinearEquiv.apply_symm_apply,h _ (P.in_neutral R)]

#print axioms XuGap.SelectedSector.turn_to_one
#print axioms XuGap.SelectedSector.Laws.unit_read
#print axioms XuGap.SelectedSector.NeutralAction
#print axioms XuGap.SelectedSector.Periodic.root
#print axioms XuGap.SelectedSector.Periodic.image
#print axioms XuGap.SelectedSector.Periodic.preimage
#print axioms XuGap.SelectedSector.Periodic.mean
#print axioms XuGap.SelectedSector.Periodic.q_read
#print axioms XuGap.SelectedSector.Periodic.scalar_act
end XuGap.SelectedSector
