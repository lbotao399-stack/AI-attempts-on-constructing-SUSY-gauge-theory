import XuGap.SpinColumnNorm

/-!
# Algebra of the compressed pair on the selected null direction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable {e : ℝ} (u : WeylPair)

omit [CompleteSpace H] in
theorem spin_bracket {Y : Type} [Ring Y] [Algebra ℂ Y]
    (a : Fin 2 → Y) (b : Y) (c : Fin 2 → Y)
    (h : ∀ i, a i*b+b*a i = (2:ℂ) • c i) :
    spinEval u a * b + b * spinEval u a = (2:ℂ) • spinEval u c := by
  simp only [spinEval,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  rw [add_add_add_comm,← smul_add,← smul_add,h,h,smul_comm (u 0) (2:ℂ),
    smul_comm (u 1) (2:ℂ),smul_add (2:ℂ)]

theorem ContinuumSector.spin_bracket (he : 0 ≤ e) :
    X.spinBandQ e u * X.spinBandBar e u + X.spinBandBar e u * X.spinBandQ e u =
      (2:ℂ) • S.rayMoment e u := by
  apply XuGap.spin_bracket
  intro i
  rw [add_comm]
  apply XuGap.spin_bracket
  intro j
  rw [add_comm]
  exact X.pauli_bracket he i j

theorem ContinuumSector.spin_ground (he : 0 < e) :
    X.spinBandQ e u X.fields.vacuum = 0 ∧ X.spinBandBar e u X.fields.vacuum = 0 := by
  have h : X.energy.core he.le X.fields.vacuum = X.fields.vacuum :=
    Subtype.ext (S.cut_ground X.ground he.le)
  have ha (i) : X.fields.susy.cutQ X.energy he.le i X.fields.vacuum = 0 := by
    change (X.fields.susy.Q i (X.energy.core he.le X.fields.vacuum) : H) = 0
    rw [h,(X.vacuum_susy i).1,Submodule.coe_zero]
  have hb (i) : X.fields.susy.cutBar X.energy he.le i X.fields.vacuum = 0 := by
    change (X.fields.susy.bar i (X.energy.core he.le X.fields.vacuum) : H) = 0
    rw [h,(X.vacuum_susy i).2,Submodule.coe_zero]
  simp [spinBandQ,spinBandBar,spinEval,Superalgebra.bandQ,Superalgebra.bandBar,he.le,ha,hb]

omit [CompleteSpace H] in
theorem spin_commutes {a : H →L[ℂ] H} {b : Fin 2 → H →L[ℂ] H}
    (h : ∀ i, Commute a (b i)) : Commute a (spinEval u b) := by
  show a * _ = _ * a
  rw [spinEval,mul_add,add_mul,mul_smul_comm,mul_smul_comm,
    smul_mul_assoc,smul_mul_assoc,(h 0).eq,(h 1).eq]

theorem ContinuumSector.spin_interior (he : 0 < e) :
    Commute (S.interior e) (X.spinBandQ e u) ∧ Commute (S.interior e) (X.spinBandBar e u) := by
  simp only [spinBandQ,spinBandBar,Superalgebra.bandQ,Superalgebra.bandBar,dif_pos he.le]
  exact ⟨spin_commutes u (fun i => (X.jointInterior.commute he i).1),
    spin_commutes _ (fun i => (X.jointInterior.commute he i).2)⟩

theorem ContinuumSector.spin_motion (he : 0 ≤ e) (x : Momentum) :
    Commute (X.spinBandQ e u) (S.move x) ∧ Commute (X.spinBandBar e u) (S.move x) :=
  ⟨(spin_commutes u fun i => (X.Q_move he i x).symm).symm,
    (spin_commutes _ fun i => (X.bar_move he i x).symm).symm⟩

#print axioms XuGap.spin_bracket
#print axioms XuGap.ContinuumSector.spin_bracket
#print axioms XuGap.ContinuumSector.spin_ground
#print axioms XuGap.spin_commutes
#print axioms XuGap.ContinuumSector.spin_interior
#print axioms XuGap.ContinuumSector.spin_motion

end XuGap
