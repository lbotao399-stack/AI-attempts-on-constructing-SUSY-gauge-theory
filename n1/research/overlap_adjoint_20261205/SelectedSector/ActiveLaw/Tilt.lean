import ActiveLaw.Squares
import ActiveLaw.Pushforward

/-! The ratio uses the original affine constant, then the linear term and each ordered quadratic product evaluated on the zero extension of the active Gaussian vector. -/
namespace XuGap.ActiveLaw
noncomputable section
open scoped BigOperators

open Matrix MeasureTheory Filter Topology
open WindowLog (Split)
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C : Matrix G G ℝ} {s : Finset G} {g : ℝ} {z : G → ℝ}
open Sprint19 ActualSelectedGramWindowBinding851 ActualFullGramEnergy851
open WindowLog (energy mean linear Inactive)
variable {I R : Type} [Fintype R] (W : Windows I G) (Y : Rows G R)
    {O : ActualPhysicalWindowResidual851.NativeWindowRoster G}
open ActualPhysicalWindowResidual851
open WindowLog (quadratic_sum row_ratio)
variable {w : G → ℝ}

def exponent (W : Windows I G) (Y : Rows G R) (C : Matrix G G ℝ) (w : G → ℝ)
    (g : ℝ) (z : W.active → ℝ) :=
  let A := fullSelectedGram W Y
  let v := fill W.active z
  (-energy W Y w / g^2) + (linear g A w (fullSelectedSource W Y) ⬝ᵥ v +
    ∑' n : ℕ, v ⬝ᵥ (((-(A*C-1))^(n+1)*A) *ᵥ v) / 2)

def tilt (W : Windows I G) (Y : Rows G R) (C : Matrix G G ℝ) (w : G → ℝ)
    (g : ℝ) (z : W.active → ℝ) := ENNReal.ofReal (Real.exp (exponent W Y C w g z))

variable (small : ‖fullSelectedGram W Y*C-1‖ < 1)
    (zero : ∀ i, i ∉ W.active → w i = 0) (split : ∀ i, i ∉ W.active → Split C i 1)
    (c : C.PosDef) (hg : 0 < g)

include small zero split c hg in
theorem evaluate (z : W.active → ℝ) :
    exponent W Y C w g z =
      -squares W Y (translate W w g z) / g^2 +
        originalRealQuadratic944 (active W.active C)⁻¹ z / 2 := by
  rw [exponent]
  rw [← row_ratio W Y small hg,← energy_fill,fill_translate W zero,originalRealQuadratic944,
    star_trivial,active_inverse c split,← fill_quadratic]
  ring

omit [Fintype G] [DecidableEq G] in
theorem translate_continuous (w : G → ℝ) (g : ℝ) : Continuous (translate W w g) := by
  unfold translate
  fun_prop

include small zero split c hg in
theorem tilt_measurable : Measurable (tilt W Y C w g) := by
  have e := ((continuous_squares W Y).comp (translate_continuous W w g)).measurable
  have q := originalRealQuadraticMeas944 (active W.active C)⁻¹
  have a : Measurable (exponent W Y C w g) := by
    rw [funext (evaluate W Y small zero split c hg)]
    exact ((e.neg.div_const _).add (q.div_const _))
  unfold tilt
  fun_prop

include small zero split c hg in
theorem pointwise (z : W.active → ℝ) :
    weight W Y g (translate W w g z) =
      originalGaussianDensity944 (active W.active C)⁻¹ z * tilt W Y C w g z := by
  rw [weight,originalGaussianDensity944,tilt,evaluate W Y small zero split c hg,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  congr 2
  ring

end
end XuGap.ActiveLaw
#print axioms XuGap.ActiveLaw.exponent
#print axioms XuGap.ActiveLaw.tilt
#print axioms XuGap.ActiveLaw.evaluate
#print axioms XuGap.ActiveLaw.translate_continuous
#print axioms XuGap.ActiveLaw.tilt_measurable
#print axioms XuGap.ActiveLaw.pointwise
