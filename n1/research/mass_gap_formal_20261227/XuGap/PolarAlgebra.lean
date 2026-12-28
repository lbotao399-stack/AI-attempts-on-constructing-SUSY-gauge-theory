import XuGap.PolarCost

/-!
# The polarized algebra, ground state and joint timelike cut
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}
variable {ι : Type} [CompleteSpace H] {X : ContinuumSector S L ι} {i k : ι}
    (u : WeylPair) (hu : spinRay u 0 = 1) (he : 0 < E)

omit [CompleteSpace H] in
theorem spinEval_commute {P : H →L[ℂ] H} {B : Fin 2 → H →L[ℂ] H}
    (h : ∀ i, Commute P (B i)) : Commute P (spinEval u B) := by
  change P * _ = _ * P
  simp only [spinEval,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,(h _).eq]

variable (X : ContinuumSector S L ι)
include he in
theorem ContinuumSector.polar_mixed :
    X.rayQ u E * X.rayBar u E + X.rayBar u E * X.rayQ u E =
      (2:ℂ) • rayMomentum S E u := by
  let Q := fun i => X.fields.susy.bandQ X.energy i E
  let B := fun i => X.fields.susy.bandBar X.energy i E
  have h : X.rayQ u E * X.rayBar u E + X.rayBar u E * X.rayQ u E =
      spinEval u (fun i => spinEval (conj u) (fun j => Q i * B j + B j * Q i)) := by
    simp only [ContinuumSector.rayQ,ContinuumSector.rayBar,spinEval,Q,B,mul_add,add_mul,
      smul_mul_assoc,mul_smul_comm,smul_add]
    module
  rw [h]
  simp only [Q,B,X.mixed_on_cut he.le,rayMomentum,pairMomentum,spinColumn,
    LinearMap.coe_mk,AddHom.coe_mk,spinEval,LinearMap.add_apply,LinearMap.smul_apply,smul_add]
  module

include he in
theorem ContinuumSector.polar_move (x : Momentum) :
    Commute (S.move x) (X.rayQ u E) ∧ Commute (S.move x) (X.rayBar u E) :=
  ⟨spinEval_commute u (fun i => (X.move_charges he.le i x).1),
    spinEval_commute (conj u) (fun i => (X.move_charges he.le i x).2)⟩

theorem ContinuumSector.energy_zero :
    X.fields.susy.P 0 X.fields.vacuum = 0 := by
  apply norm_eq_zero.mp
  exact le_antisymm ((X.energy.low 0 le_rfl _ X.ground).trans (by simp)) (norm_nonneg _)

include he in
theorem ContinuumSector.polar_zero :
    X.rayQ u E X.fields.vacuum = 0 ∧ X.rayBar u E X.fields.vacuum = 0 := by
  have h (i) := X.interior.charge_actions X.fields.vacuum X.energy_zero i he
  simp only [ContinuumSector.rayQ,ContinuumSector.rayBar,spinEval,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,(h _).1.2.1,(h _).2.2.1,smul_zero,add_zero,and_self]

include he in
theorem ContinuumSector.polar_inter :
    Commute (S.interiorCut E) (X.rayQ u E) ∧ Commute (S.interiorCut E) (X.rayBar u E) := by
  have h (i) := X.interior.charge_actions X.fields.vacuum X.energy_zero i he
  exact ⟨spinEval_commute u (fun i => (h i).1.2.2),
    spinEval_commute (conj u) (fun i => (h i).2.2.2)⟩

#print axioms XuGap.spinEval_commute
#print axioms XuGap.ContinuumSector.polar_mixed
#print axioms XuGap.ContinuumSector.polar_move
#print axioms XuGap.ContinuumSector.energy_zero
#print axioms XuGap.ContinuumSector.polar_zero
#print axioms XuGap.ContinuumSector.polar_inter

end XuGap
