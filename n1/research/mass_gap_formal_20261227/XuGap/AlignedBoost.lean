import XuGap.LongSymbol

/-!
# Rotating the spin axes before boosting

The rotation is independent of the boost parameter.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {g : Λ} {u v : WeylPair} {x k : Momentum} {E : ℝ}
variable (r : RestAxes B u)

def SpinKinematics.longLift (B : SpinKinematics Z.action) (E : ℝ) : Λ :=
  (B.full (longSpin (boostFactor E (1/2))) (longSpin_unit (boostFactor_ne _ _))).choose

theorem SpinKinematics.long_matrix (B : SpinKinematics Z.action) (E : ℝ) :
    B.matrix (B.longLift E) = longSpin (boostFactor E (1/2)) :=
  (B.full _ (longSpin_unit (boostFactor_ne _ _))).choose_spec

def RestAxes.boost (e : GapScale) : AdaptedBoost Z.action e where
  g := B.longLift e * r.rot
  axes := r.isom
  time := r.isom_time
  map k := by
    have a : splitPosition (r.isom k) =
        Z.action.momentum r.rot (splitPosition k) := split_joint _
    rw [Z.action.productMomentum,← a]
    exact SpinKinematics.longitudinal_action e.prop.1 (B.long_matrix e) _

theorem RestAxes.boost_matrix (e : GapScale) :
    B.matrix (r.boost e).g = longSpin (boostFactor e (1/2)) * B.matrix r.rot := by
  rw [RestAxes.boost]
  simp only [map_mul,B.long_matrix]

theorem RestAxes.left (e : GapScale) :
    boostFactor e (1/2) • B.matrix (r.boost e).g u = spinUnit 0 := by
  have h : B.matrix r.rot u = spinUnit 0 := r.align 0
  rw [r.boost_matrix,Module.End.mul_apply,h,(longSpin_standard _).1,
    smul_inv_smul₀ (boostFactor_ne _ _)]

theorem opposite_zero : oppositeColumn (spinUnit 0) = spinUnit 1 := by
  ext i
  fin_cases i <;> simp [oppositeColumn,spinUnit,Pi.single_apply]

theorem RestAxes.right (e : GapScale) :
    dottedMap (B.matrix (r.boost e).g) (oppositeColumn u) =
      boostFactor e (1/2) • oppositeColumn (spinUnit 0) := by
  have h : B.matrix r.rot (conj (oppositeColumn u)) = spinUnit 1 := r.align 1
  rw [r.boost_matrix,opposite_zero]
  change conj (longSpin _ (B.matrix r.rot (conj (oppositeColumn u)))) = _
  rw [h,(longSpin_standard _).2]
  ext i
  fin_cases i <;> simp [spinUnit,Pi.single_apply,boostFactor_conj]

#print axioms XuGap.SpinKinematics.long_matrix
#print axioms XuGap.RestAxes.boost_matrix
#print axioms XuGap.RestAxes.left
#print axioms XuGap.opposite_zero
#print axioms XuGap.RestAxes.right

end XuGap
