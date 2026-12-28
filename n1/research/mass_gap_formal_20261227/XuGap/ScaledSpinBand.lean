import XuGap.SpinColumnPair
import XuGap.PhysicalOddShell

/-!
# A single normalization for both inner variations in scaled units
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable (e : GapScale) (u : WeylPair) {E : ℝ}

def rootScale : ℂ := ↑(Real.sqrt ((e:ℝ)⁻¹))

def ContinuumSector.columnQ (E : ℝ) := rootScale e • X.spinBandQ (E*e) u
def ContinuumSector.columnBar (E : ℝ) := rootScale e • X.spinBandBar (E*e) u

def JointSpectrum.columnMoment (S : JointSpectrum H) (E : ℝ) :=
  (↑((e:ℝ)⁻¹) : ℂ) • S.rayMoment (E*e) u

theorem rootScale_square : rootScale e * rootScale e = ↑((e:ℝ)⁻¹) := by
  rw [rootScale,← Complex.ofReal_mul,Real.mul_self_sqrt (inv_pos.mpr e.property.1).le]

theorem ContinuumSector.column_mixed (he : 0 < E) :
    X.columnQ e u E * X.columnBar e u E + X.columnBar e u E * X.columnQ e u E =
      (2:ℂ) • S.columnMoment e u E := by
  rw [columnQ,columnBar,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
    ← smul_add,← smul_add,X.spin_bracket u (mul_pos he e.property.1).le,
    smul_smul,rootScale_square,JointSpectrum.columnMoment,smul_comm]

omit [CompleteSpace H] in
theorem charge_units (_he : 0 < E) {Q : H →L[ℂ] H} (h : ‖Q‖ ≤ 2*Real.sqrt (E*e)) :
    ‖rootScale e • Q‖ ≤ 2*Real.sqrt E := by
  rw [norm_smul (rootScale e) Q,rootScale,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_left_comm,← Real.sqrt_mul (inv_pos.mpr e.property.1).le,mul_left_comm,
    inv_mul_cancel₀ e.property.1.ne',mul_one]

theorem ContinuumSector.column_bound (he : 0 < E) (hu : spinRay u 0 = 1) :
    ‖X.columnQ e u E‖ ≤ 2*Real.sqrt E ∧ ‖X.columnBar e u E‖ ≤ 2*Real.sqrt E :=
  ⟨charge_units e he (X.spin_cost (mul_pos he e.property.1).le hu).1,
    charge_units e he (X.spin_cost (mul_pos he e.property.1).le hu).2⟩

theorem ContinuumSector.column_zero (he : 0 < E) :
    X.columnQ e u E X.fields.vacuum = 0 ∧ X.columnBar e u E X.fields.vacuum = 0 := by
  have h := X.spin_ground u (mul_pos he e.property.1)
  simp [columnQ,columnBar,h.1,h.2]

omit [CompleteSpace H] in
theorem commute_scale {a b : H →L[ℂ] H} (h : Commute a b) (c : ℂ) :
    Commute a (c • b) := by
  show a * _ = _ * a
  rw [mul_smul_comm,smul_mul_assoc,h.eq]

theorem ContinuumSector.column_preserve (he : 0 < E) :
    Commute (S.interior (E*e)) (X.columnQ e u E) ∧
      Commute (S.interior (E*e)) (X.columnBar e u E) := by
  have h := X.spin_interior u (mul_pos he e.property.1)
  exact ⟨commute_scale h.1 _,commute_scale h.2 _⟩

omit [CompleteSpace H] in
theorem JointSpectrum.column_slope (S : JointSpectrum H) (D : ℝ → H →L[ℂ] H)
    (x : Momentum) :
    HasLineDerivAt ℝ (sliceTranslate S e D E)
      (translationAction (S.columnMoment e u E) (sliceTranslate S e D E x)) x (spinRay u) := by
  let f (p) := (↑((e:ℝ)⁻¹) : ℂ) * raySymbol (E*e) u p
  have h : DirectionSymbol (E*e) ((e:ℝ)⁻¹ • spinRay u) f := by
    refine ⟨(S.ray_direction (E*e) u).1.scale _,?_⟩
    intro p hp
    unfold f
    rw [(S.ray_direction (E*e) u).2 p hp,real_inner_smul_right,
      Complex.ofReal_mul,mul_assoc]
  have g : S.read f = S.columnMoment e u E := by
    unfold f
    rw [S.scale _ (S.read_ray _ _).1,(S.read_ray _ _).2]
    rfl
  rw [← g]
  exact h.derivative _ S x

#print axioms XuGap.rootScale_square
#print axioms XuGap.ContinuumSector.column_mixed
#print axioms XuGap.charge_units
#print axioms XuGap.ContinuumSector.column_bound
#print axioms XuGap.ContinuumSector.column_zero
#print axioms XuGap.commute_scale
#print axioms XuGap.ContinuumSector.column_preserve
#print axioms XuGap.JointSpectrum.column_slope

end XuGap
