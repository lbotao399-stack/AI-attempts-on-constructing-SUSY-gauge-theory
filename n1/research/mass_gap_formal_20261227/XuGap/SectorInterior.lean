import XuGap.InvariantFrequency
import XuGap.PhysicalShell
import XuGap.ClockMotion

/-!
# Joint energy and interior cutoffs on the original Hilbert space

The conditional sector already specifies the four translation
generators. Their bounded-frequency representatives determine both
the mass norm and the common shell action.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


theorem ContinuumSector.moment_vector (j : HookIdx) {e : ℝ} (he : 0 ≤ e) (x : H) :
    (X.fields.susy.P j (X.energy.core he x) : H) = S.axisMoment j e x := by
  have h := congrArg Subtype.val (X.moment_on_band j he x).symm
  change _ = S.cut e (S.axisMoment j e x) at h
  refine h.trans ?_
  rw [← ContinuousLinearMap.mul_apply]
  have u : Commute (S.axisMoment j e) (S.cut e) := S.cut_comm (momentum_bounded _ _) _
  rw [u.symm.eq,S.axis_support]

theorem ContinuumSector.moment_square (j : HookIdx) {e : ℝ} (he : 0 ≤ e) (x : H) :
    ((X.fields.susy.P j ^ 2) (X.energy.core he x) : H) = (S.axisMoment j e ^ 2) x := by
  rw [pow_two,pow_two,Module.End.mul_apply,ContinuousLinearMap.mul_apply]
  have h : X.fields.susy.P j (X.energy.core he x) = X.energy.core he (S.axisMoment j e x) :=
    (X.moment_on_band j he x).symm
  rw [h,X.moment_vector j he]

theorem ContinuumSector.mass_formula {e : ℝ} (he : 0 ≤ e) (x : H) :
    (massOperator X.fields.susy (X.energy.core he x) : H) =
      S.read (invariantFrequency e) x := by
  rw [S.invariant_operator,massOperator]
  simp only [LinearMap.sub_apply,LinearMap.add_apply,Submodule.coe_sub,Submodule.coe_add,
    ContinuousLinearMap.sub_apply,X.moment_square _ he]
  abel

def ContinuumSector.jointInterior :
    JointInterior X.fields.susy X.energy S.interior where
  μ := S.vectorMeasure
  hermitian e _ := (S.interior_band e).hermitian
  idem e _ := (S.interior_band e).idem
  mass e _ x := S.setMeasure (timelikeCut_measurable e) x
  calculus e he x := by
    rw [S.invariant_mass_read,← X.mass_formula he.le]
    rfl

omit [CompleteSpace H] in
theorem JointSpectrum.interior_move (J : JointSpectrum H) (x : Momentum) (e : ℝ) :
    Commute (J.interior e) (J.move x) :=
  J.borel_commute (setSymbol_bounded (timelikeCut_measurable e)) (translationWave_bounded _)

def JointSpectrum.finiteShift (J : JointSpectrum H) (e : ℝ) (x : Momentum) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ContinuousLinearMap.mulLeftRight ℂ _ (J.bandWave (max e 0) x) (J.bandWave (max e 0) (-x))

omit [CompleteSpace H] in
theorem JointSpectrum.finiteShift_apply (J : JointSpectrum H) (e : ℝ) (x : Momentum)
    (A : H →L[ℂ] H) :
    J.finiteShift e x A = J.transport x (compressed (J.cut (max e 0)) A) :=
  (J.bandWave_transport A x).symm

theorem ContinuumSector.finite_vacuum (e : ℝ) (x : Momentum) (A : H →L[ℂ] H) :
    ‖S.interior e (S.finiteShift e x A X.fields.vacuum)‖ ≤
      ‖S.interior e (A X.fields.vacuum)‖ := by
  let u := (X.fields.vacuum : H)
  change ‖S.interior e (S.finiteShift e x A u)‖ ≤ ‖S.interior e (A u)‖
  have hg : S.move (-x) u = u := S.fixed_of_ground X.ground _
  have he : S.cut (max e 0) u = u := S.cut_ground X.ground (le_max_right _ _)
  have hi : Commute (S.interior e) (S.cut (max e 0)) :=
    S.cut_comm (setSymbol_bounded (timelikeCut_measurable e)) _
  rw [S.finiteShift_apply,S.transport_apply,compressed]
  simp only [ContinuousLinearMap.mul_apply,hg,he]
  rw [← ContinuousLinearMap.mul_apply,(S.interior_move x e).eq,
    ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply (S.interior e),hi.eq,
    ContinuousLinearMap.mul_apply]
  exact ((S.move x).le_of_opNorm_le (S.move_contract _) _).trans
    (by rw [one_mul]; exact (S.cut_band _).apply _)

def ContinuumSector.shell :
    ShellTranslations S.interior (X.fields.vacuum : H) where
  shift := S.finiteShift
  continuous e A := by
    have h := S.bandWave_cont (le_max_right e 0)
    exact (h.mul continuous_const).mul (h.comp continuous_neg)
  norm e x := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro A
    rw [one_mul]
    exact block_norm _ A _ (S.bandWave_norm _ _) (S.bandWave_norm _ _)
  vacuum := X.finite_vacuum

theorem ContinuumSector.shell_shift {e : ℝ} (he : 0 ≤ e)
    {A : H →L[ℂ] H} (h : compressed (S.cut e) A = A) (x : Momentum) :
    X.shell.shift e x A = S.transport x A := by
  change S.finiteShift e x A = _
  rw [S.finiteShift_apply,max_eq_left he,h]

theorem ContinuumSector.shell_agrees : X.shell.agrees S :=
  fun _ he _ _ h => X.shell_shift he.le h

#print axioms XuGap.ContinuumSector.moment_vector
#print axioms XuGap.ContinuumSector.moment_square
#print axioms XuGap.ContinuumSector.mass_formula
#print axioms XuGap.JointSpectrum.interior_move
#print axioms XuGap.JointSpectrum.finiteShift_apply
#print axioms XuGap.ContinuumSector.finite_vacuum
#print axioms XuGap.ContinuumSector.shell_shift
#print axioms XuGap.ContinuumSector.shell_agrees

end XuGap
