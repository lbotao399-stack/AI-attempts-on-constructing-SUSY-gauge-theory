import XuGap.CartesianModes
import XuGap.AngularCoefficients

/-!
# Concrete polynomial realization for every truncation degree

The coefficients use one fixed linear section of restriction. This
permits redundant coordinates, including all lower degree monomials.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

attribute [local instance] angularHilbert_finite
variable (d : ℕ)

def cartesianRead : AngularHilbert d →ₗ[ℂ] cartesianSpan d :=
  (angularRead d).codRestrict _ fun f => (angularRead_centered d f).1

def cartesianCoeff (i : AngleIndex d) : AngularHilbert d →ₗ[ℂ] ℂ :=
  (LinearMap.proj i).comp ((angleSection d).comp (cartesianRead d))

theorem cartesianCoeff_eq (f : AngularHilbert d) (ω : UnitSphere₃) :
    (cartesianModes d).val f ω = ∑ i : AngleIndex d,
      cartesianCoeff d i f * ∏ j, (ω.val (i.2 j) : ℂ) := by
  have e := congrArg (fun g : AngleTest => g ω) (angleSection_sum (cartesianRead d f))
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,indexedMonomial,
    angleMonomial_apply] at e
  exact e.symm

theorem cartesianModes_stable (S : Momentum ≃ₗᵢ[ℝ] Momentum) (f : AngularHilbert d) :
    ∃ g, ∀ ω, (cartesianModes d).val g ω = (cartesianModes d).val f (sphereTurn S ω) := by
  have e : anglePull S ((cartesianModes d).val f) ∈ LinearMap.range (cartesianModes d).val := by
    rw [cartesianModes_range]
    exact centeredAngles_stable S _ (angularRead_centered d f)
  obtain ⟨g,hg⟩ := e
  exact ⟨g,fun ω => by rw [hg,anglePull_eval]⟩

def angleList := (Fintype.equivFin (AngleIndex d)).symm

def cartesianTable : ModePolynomial (cartesianModes d) where
  n := Fintype.card (AngleIndex d)
  degree i := (angleList d i).1.val
  row i := (angleList d i).2
  coeff i := cartesianCoeff d (angleList d i)
  restrict f ω := by
    rw [cartesianCoeff_eq]
    exact ((angleList d).sum_comp (fun i => cartesianCoeff d i f *
      ∏ j, (ω.val (i.2 j) : ℂ))).symm
  stable := cartesianModes_stable d

#print axioms XuGap.cartesianCoeff_eq
#print axioms XuGap.cartesianModes_stable

end XuGap
