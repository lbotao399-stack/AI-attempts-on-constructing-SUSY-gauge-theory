import XuGap.SpinExponential
import XuGap.LongTurn
import XuGap.CoordinateTurn
import XuGap.TensorCircle

/-!
# The real left Cartan circle on a field and on the selected slots

With the time component multiplied by minus i, left multiplication by
diag(exp(it/2),exp(-it/2)) rotates both the 03 and 12 planes by the
negative half angle in the coordinateTurn convention.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {B₀ : TensorBasis V} {m : ℕ}

def leftPlaneTurn (t : ℝ) : Momentum ≃ₗᵢ[ℝ] Momentum :=
  (longTurn (-t/2)).trans (coordinateTurn (1,2) (-t/2))

theorem angle_exp_rate (c : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * t * c)) (Complex.I * c) 0 := by
  have h : HasDerivAt (fun t : ℂ => Complex.exp (Complex.I * t * c))
      (Complex.I * c) ((0:ℝ):ℂ) := by
    simpa using (((hasDerivAt_id' (0:ℂ)).const_mul Complex.I).mul_const c).cexp
  exact h.comp_ofReal

theorem TensorBasis.angle_rate (B₀ : TensorBasis V) (v : V) (f : V →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t : ℝ => f (B₀.angle B₀.leftLevel t v))
      (Complex.I * f (B₀.axis diagonalRate v)) 0 := by
  rw [← B₀.decompose v]
  simp only [map_sum,map_smul,B₀.angle_basis,B₀.axis_basis,smul_eq_mul,Finset.mul_sum]
  refine HasDerivAt.sum fun i _ => ?_
  convert ((angle_exp_rate (B₀.leftLevel i)).mul_const (f (B₀.basis i))).const_mul
    (B₀.basis.repr v i) using 1
  ring

variable (A : TensorWindow B₀ m)

def TensorWindow.circle : TensorCircle (B₀.axis diagonalRate)
    (A.compress (B₀.axis diagonalRate)) where
  rot := leftPlaneTurn
  spin t := B₀.angle B₀.leftLevel t
  slots t := A.compress (B₀.angle B₀.leftLevel t)
  start x := by
    rw [Complex.ofReal_zero,B₀.angle_zero,compress,LinearMap.comp_apply,LinearMap.comp_apply,
      Module.End.one_apply,A.read_restore]
  output := B₀.angle_rate
  input x i := B₀.angle_rate (A.restore x) (B₀.basis.coord (A.labels i))

#print axioms XuGap.angle_exp_rate
#print axioms XuGap.TensorBasis.angle_rate

end XuGap
