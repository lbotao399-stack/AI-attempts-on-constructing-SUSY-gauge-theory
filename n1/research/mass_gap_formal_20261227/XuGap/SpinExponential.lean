import XuGap.WindowAction

/-!
# Entire diagonal actions on the algebraic field space

The parameter is an angle. The same exponential convention applies to
the left circle and to the Wick rotation mixing time with a spatial axis.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {B₀ : TensorBasis V} {m : ℕ}

variable (B₀) (w : B₀.L.indices → ℂ)

def TensorBasis.angle (z : ℂ) : Module.End ℂ V :=
  B₀.basis.constr ℂ fun i => Complex.exp (Complex.I * z * w i) • B₀.basis i

theorem TensorBasis.angle_basis (z : ℂ) (i : B₀.L.indices) :
    B₀.angle w z (B₀.basis i) = Complex.exp (Complex.I * z * w i) • B₀.basis i :=
  Basis.constr_basis _ _ _ _

theorem TensorBasis.angle_zero : B₀.angle w 0 = 1 := by
  apply B₀.basis.ext
  intro i
  simp [B₀.angle_basis]

theorem TensorBasis.angle_entire (v : V) (f : V →ₗ[ℂ] ℂ) :
    Differentiable ℂ (fun z => f (B₀.angle w z v)) := by
  rw [← B₀.decompose v]
  simp only [map_sum,map_smul,B₀.angle_basis,smul_eq_mul]
  refine Differentiable.sum fun i _ => ?_
  fun_prop

def TensorBasis.leftLevel (i : B₀.L.indices) : ℂ := spinLevel _ i.2.1

theorem slotCartan_basis (m n : ℕ) (i : Fin (m+1) × Fin (n+1)) :
    slotCartan m n (Pi.basisFun ℂ _ i) = spinLevel m i.1 • Pi.basisFun ℂ _ i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [slotCartan]
  simp [slotCartan,Pi.basisFun_apply,Pi.single_apply,h,Ne.symm h]

theorem TensorBasis.axis_basis (i : B₀.L.indices) :
    B₀.axis diagonalRate (B₀.basis i) = B₀.leftLevel i • B₀.basis i := by
  obtain ⟨k,j⟩ := i
  rw [← B₀.inject_unit,B₀.axis_read]
  change B₀.inject k (slotCartan _ _ _) = _
  rw [slotCartan_basis,map_smul]
  rfl

#print axioms XuGap.TensorBasis.angle_basis
#print axioms XuGap.TensorBasis.angle_zero
#print axioms XuGap.TensorBasis.angle_entire
#print axioms XuGap.slotCartan_basis
#print axioms XuGap.TensorBasis.axis_basis

end XuGap
