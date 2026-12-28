import D4Bridge.MeasuredLorentz

/-! On the measured chart, both the continuum Lorentz structure and its parity are uniquely determined. Recover the physical charge law from its two columns. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}

theorem lorentz_charge (R : PointLorentz C B) : B.chargeLaw := by
  intro g j i
  rw [R.charge]
  congr 1
  fin_cases j <;> simp [ContinuumSector.coreQ,spinEval,spinUnit,Pi.single_apply]

theorem lorentz_unique (par : testParity C) (det : slotDetection C)
    (R R' : PointLorentz C B) : R = R' := by
  have h : R.act = R'.act := by
    apply MonoidHom.ext
    intro g
    exact LinearMap.ext (fun v => unique_image par det (R.field g v) (R'.field g v))
  cases R
  cases R'
  congr

theorem parity_unique {R : PointLorentz C B} (P Q : PointParity R) : P = Q := by
  have h : P.sign = Q.sign := by
    apply LinearMap.ext
    intro v
    apply F.detects
    intro t p
    rw [P.test,Q.test]
  cases P
  cases Q
  congr

theorem recover_lorentz {R : PointLorentz C B} (P : PointParity R) (k : C.realTests)
    (kt : C.allTests) (names : C.exhausts) :
    measuredLorentz (labels_parity P.label) (detect_of_real_tests k kt)
      ((exhausts_iff P).mp names) (lorentz_charge R) R.current = R :=
  lorentz_unique (labels_parity P.label) (detect_of_real_tests k kt) _ _

#print axioms XuGap.NativeSchwartz.lorentz_charge
#print axioms XuGap.NativeSchwartz.lorentz_unique
#print axioms XuGap.NativeSchwartz.parity_unique
#print axioms XuGap.NativeSchwartz.recover_lorentz
end XuGap.NativeSchwartz
