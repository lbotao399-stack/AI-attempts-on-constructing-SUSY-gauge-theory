import GoT.Compat
import GoT.Defs

/-!
# A spatial derivative of the charge profile
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory Filter
namespace LocalStress
variable {T : Theory}

def spatialDer (j : Fin 4) (f : Test) : Test :=
  LineDeriv.lineDerivOp (EuclideanSpace.single j (1:ℝ)) f

theorem spatialDer_apply (j : Fin 4) (f : Test) (x) :
    spatialDer j f x = fderiv ℝ f x (EuclideanSpace.single j 1) :=
  SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _

theorem flat_line (j : Fin 4) (f : Test) (x : E4)
    (h : ∀ᶠ t : ℝ in nhds 0, f (x + t • EuclideanSpace.single j 1) = f x) :
    spatialDer j f x = 0 := by
  let y : E4 := EuclideanSpace.single j 1
  have hf : DifferentiableAt ℝ f x := f.differentiableAt
  rw [spatialDer_apply, ← hf.lineDeriv_eq_fderiv]
  change deriv (fun t : ℝ => f (x + t • y)) 0 = 0
  rw [Filter.EventuallyEq.deriv_eq (show (fun t : ℝ => f (x + t • y)) =ᶠ[nhds 0]
    (fun _ => f x) from h), deriv_const]

#print axioms LocalStress.spatialDer
#print axioms LocalStress.spatialDer_apply
#print axioms LocalStress.flat_line
end LocalStress
