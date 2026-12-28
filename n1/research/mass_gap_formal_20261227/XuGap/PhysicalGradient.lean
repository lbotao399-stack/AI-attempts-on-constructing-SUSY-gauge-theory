import XuGap.PointWard
import XuGap.SectorConclusion

/-!
# First derivatives of the real tensor at a finite energy
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


def JointSpectrum.axisMoment (S : JointSpectrum H) (j : Fin 4) (e : ℝ) :=
  S.read (momentumSymbol j e)

omit [CompleteSpace H] in
theorem JointSpectrum.axis_support (S : JointSpectrum H) (j : Fin 4) (e : ℝ) :
    S.axisMoment j e * S.cut e = S.axisMoment j e := by
  unfold axisMoment cut
  rw [← S.mul (momentum_bounded _ _) (energySymbol_bounded _)]
  congr 1
  funext p
  by_cases h : p.1 ≤ e <;> simp [energySymbol,momentumSymbol,h]

omit [CompleteSpace H] in
theorem JointSpectrum.axis_inner (S : JointSpectrum H) (j : Fin 4) (e : ℝ) (u v : H) :
    ⟪S.axisMoment j e u,v⟫_ℂ = ⟪u,S.axisMoment j e v⟫_ℂ := by
  have h : (fun p => star (momentumSymbol j e p)) = momentumSymbol j e := by
    funext p
    unfold momentumSymbol
    split <;> simp
  exact (S.starLaw (momentum_bounded _ _) u v).trans (by rw [h]; rfl)

theorem ContinuumSector.moment_on_band (j : HookIdx) {e : ℝ} (he : 0 ≤ e) (v : H) :
    (S.input e).includeBand (S.axisMoment j e v) =
      X.fields.susy.P j ((S.input e).includeBand v) := by
  let w := (S.input e).includeBand v
  have h : (X.fields.susy.P j w : H) = S.cut e (X.fields.susy.P j w) :=
    X.generator_map j (S.cut e) w w ((S.cut_band e).idem v).symm
      (fun _ => (S.U_cut _ _).symm)
  apply Subtype.ext
  change S.cut e (S.axisMoment j e v) = (X.fields.susy.P j w : H)
  rw [h,X.generators j e he]
  change S.cut e (S.axisMoment j e v) = S.axisMoment j e (S.cut e v)
  rw [← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply]
  exact congrArg (fun A : H →L[ℂ] H => A v) (S.cut_comm (momentum_bounded _ _) e).symm.eq

variable (i : TripleIndex → ι)

def ContinuumSector.tensorGrad (p : HookIdx × TripleIndex) (e : ℝ) :=
  Complex.I • (S.axisMoment p.1 e * X.tensorFamily i p.2 e -
    X.tensorFamily i p.2 e * S.axisMoment p.1 e)

theorem ContinuumSector.gradient_entry (j : HookIdx) (p : TripleIndex) {e : ℝ}
    (he : 0 ≤ e) (u v : H) :
    ⟪u,X.tensorGrad i (j,p) e v⟫_ℂ = Complex.I *
      ((X.fields.form (i p)).read 0 (X.fields.susy.P j ((S.input e).includeBand u))
        ((S.input e).includeBand v) -
       (X.fields.form (i p)).read 0 ((S.input e).includeBand u)
        (X.fields.susy.P j ((S.input e).includeBand v))) := by
  simp only [tensorGrad,tensorFamily,originOp,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,inner_smul_right,
    inner_sub_right]
  rw [← S.axis_inner,physicalPoint_element,physicalPoint_element,X.moment_on_band j he,
    X.moment_on_band j he]

#print axioms XuGap.JointSpectrum.axis_support
#print axioms XuGap.JointSpectrum.axis_inner
#print axioms XuGap.ContinuumSector.moment_on_band
#print axioms XuGap.ContinuumSector.gradient_entry

end XuGap
