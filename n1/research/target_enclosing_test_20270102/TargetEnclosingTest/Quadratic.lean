import TargetEnclosingTest.Tensor

/-! Local computation of the exact Hessian of the Euclidean quadratic. Neither the quadratic nor an affine function is treated as a Schwartz test. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
def factor (a : ℂ) : ℝ →L[ℝ] ℂ := (a / 6) • Complex.ofRealCLM

def parabola (a : ℂ) (x : E4) := factor a (‖x‖^2)

def slope (a : ℂ) (i : I4) : E4 →L[ℝ] ℂ :=
  (a / 3) • (Complex.ofRealCLM.comp (EuclideanSpace.proj i))

theorem first (a : ℂ) (x : E4) (i : I4) :
    fderiv ℝ (parabola a) x (e i) = slope a i x := by
  have h : DifferentiableAt ℝ (fun y : E4 => ‖y‖^2) x := DifferentiableAt.norm_sq (𝕜 := ℝ) differentiableAt_id
  have m := (factor a).hasFDerivAt.comp x h.hasFDerivAt
  unfold parabola
  rw [show (fun x : E4 => factor a (‖x‖^2)) =
    (factor a) ∘ fun x => ‖x‖^2 from rfl, m.fderiv, fderiv_norm_sq_apply]
  simp [slope,factor,e,innerSL_apply_apply,EuclideanSpace.inner_single_right]
  ring

theorem second (a : ℂ) (i j : I4) : slope a j (e i) = a / 3 * delta i j := by
  by_cases q : i = j
  · subst i; simp [slope,e,delta]
  simp [slope,e,delta,q,Ne.symm q]

theorem hessian {g : Tst} {x : E4} {a : ℂ} (m : ⇑g =ᶠ[𝓝 x] parabola a)
    (i j : I4) :
    d i (d j g) x = a / 3 * delta i j := by
  have k : ⇑(d j g) =ᶠ[𝓝 x] ⇑(slope a j) := by
    filter_upwards [m.fderiv (𝕜 := ℝ)] with y t
    rw [d_apply,t,first]
  rw [d_apply,k.fderiv_eq,(slope a j).fderiv,second]

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.factor
#print axioms TargetEnclosingTest.parabola
#print axioms TargetEnclosingTest.slope
#print axioms TargetEnclosingTest.first
#print axioms TargetEnclosingTest.second
#print axioms TargetEnclosingTest.hessian
