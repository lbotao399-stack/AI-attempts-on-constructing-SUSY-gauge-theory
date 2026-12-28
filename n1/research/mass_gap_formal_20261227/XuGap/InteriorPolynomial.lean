import XuGap.InteriorProjection
import XuGap.InteriorGenerators

/-!
# The mass polynomial in the bounded joint calculus
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace XuGap

def massSymbol (E : ℝ) (p : FourMomentum) : ℂ :=
  momentumSymbol 0 E p * momentumSymbol 0 E p -
  momentumSymbol 1 E p * momentumSymbol 1 E p -
  momentumSymbol 2 E p * momentumSymbol 2 E p -
  momentumSymbol 3 E p * momentumSymbol 3 E p

theorem massSymbol_bounded (E : ℝ) : BoundedSymbol (massSymbol E) := by
  have h (j : Fin 4) := (momentum_bounded j E).product (momentum_bounded j E)
  exact (((h 0).diff (h 1)).diff (h 2)).diff (h 3)

theorem massSymbol_value (E : ℝ) (p : FourMomentum) :
    massSymbol E p = if ‖p.2‖ ≤ p.1 ∧ p.1 ≤ E then ↑(massPolynomial (jointVector p))
      else 0 := by
  by_cases hp : ‖p.2‖ ≤ p.1 ∧ p.1 ≤ E
  · simp only [massSymbol,momentumSymbol,if_pos hp,massPolynomial,jointVector_component,
      Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_pow]
    ring
  simp [massSymbol,momentumSymbol,hp]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

theorem JointSpectrum.mass_integral (E : ℝ) (x : H) :
    (∫⁻ k in forwardCut E, ENNReal.ofReal (massPolynomial k ^ 2) ∂S.fourMeasure x) =
      ENNReal.ofReal (‖S.read (massSymbol E) x‖^2) := by
  have hm : Measurable ((forwardCut E).indicator (fun k => ENNReal.ofReal (massPolynomial k ^ 2))) :=
    (ENNReal.measurable_ofReal.comp
    (massPolynomial_cont.pow 2).measurable).indicator (forwardCut_measurable E)
  rw [← S.square_lintegral (massSymbol_bounded E),← lintegral_indicator
    (forwardCut_measurable E),JointSpectrum.fourMeasure,lintegral_map hm
      jointVector.continuous.measurable]
  apply lintegral_congr
  intro p
  simp only [indicator, jointVector_forward, massSymbol_value]
  split <;> simp [Complex.norm_real,Real.norm_eq_abs,sq_abs]

variable {S} {L ι : Type*} [Group L] [TopologicalSpace L] [CompleteSpace H]
    (X : ContinuumSector S L ι)

theorem ContinuumSector.mass_action {E : ℝ} (he : 0 ≤ E) (x : H) :
    (massOperator X.fields.susy (X.energy.core he x) : H) = S.read (massSymbol E) x := by
  have h (j : Fin 4) := (momentum_bounded j E).product (momentum_bounded j E)
  have hv (j : Fin 4) : ((X.fields.susy.P j ^ 2) (X.energy.core he x) : H) =
      S.read (fun p => momentumSymbol j E p * momentumSymbol j E p) x :=
    (X.generators j).squared he x
  unfold massSymbol massOperator
  rw [S.sub (((h 0).diff (h 1)).diff (h 2)) (h 3),S.sub ((h 0).diff (h 1)) (h 2),
    S.sub (h 0) (h 1)]
  simp only [LinearMap.sub_apply,LinearMap.add_apply,Submodule.coe_sub,Submodule.coe_add,
    hv,ContinuousLinearMap.sub_apply]
  abel

def ContinuumSector.interior : JointInterior X.fields.susy X.energy S.interiorCut where
  μ := S.fourMeasure
  hermitian E _ := (S.interiorBand E).hermitian
  idem E _ := (S.interiorBand E).idem
  mass E _ := S.interior_mass E
  calculus E he x := by
    rw [S.mass_integral]
    exact congrArg (fun v : H => ENNReal.ofReal (‖v‖^2)) (X.mass_action he.le x).symm

#print axioms XuGap.massSymbol_bounded
#print axioms XuGap.massSymbol_value
#print axioms XuGap.JointSpectrum.mass_integral
#print axioms XuGap.ContinuumSector.mass_action

end XuGap
