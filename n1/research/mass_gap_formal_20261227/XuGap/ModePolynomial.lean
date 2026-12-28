import XuGap.InverseWick

/-!
# Polynomial realizations of a finite sum of real sphere harmonics

The coordinates may be redundant and of unequal degrees. Only ordinary
real rotation invariance of the test space is assumed.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

attribute [local instance] sphere_compact

variable {α : Type}
variable {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (A : AngleModes ρ G E)

structure ModePolynomial (A : AngleModes ρ G E) where
  n : ℕ
  degree : Fin n → ℕ
  row : ∀ i, Fin (degree i) → Fin 4
  coeff : Fin n → E →ₗ[ℂ] ℂ
  restrict : ∀ f ω, A.val f ω = ∑ i, coeff i f * ∏ j, (ω.val (row i j) : ℂ)
  stable : ∀ (S : Momentum ≃ₗᵢ[ℝ] Momentum) f, ∃ g,
    ∀ ω, A.val g ω = A.val f (sphereTurn S ω)

variable {A} (Y : ModePolynomial A)

def ModePolynomial.value (x : Fin 4 → ℂ) : E →ₗ[ℂ] ℂ :=
  ∑ i, (∏ j, x (Y.row i j)) • Y.coeff i

omit [FiniteDimensional ℂ E] in
theorem ModePolynomial.value_apply (x : Fin 4 → ℂ) (f : E) :
    Y.value x f = ∑ i, Y.coeff i f * ∏ j, x (Y.row i j) := by
  simp only [value,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm]

omit [FiniteDimensional ℂ E] in
theorem ModePolynomial.on_sphere (ω : UnitSphere₃) (f : E) :
    Y.value (fun j => ω.val j) f = A.val f ω := by
  rw [Y.value_apply,Y.restrict]

omit [FiniteDimensional ℂ E] in
theorem ModePolynomial.value_entire {x : ℂ → Fin 4 → ℂ}
    (h : ∀ k, Differentiable ℂ (fun z => x z k)) (f : E) :
    Differentiable ℂ (fun z => Y.value (x z) f) := by
  simp_rw [value_apply]
  exact Differentiable.sum fun i _ => Differentiable.const_mul
    (Differentiable.finset_prod fun j _ => h (Y.row i j)) _

#print axioms XuGap.ModePolynomial.value_apply
#print axioms XuGap.ModePolynomial.on_sphere
#print axioms XuGap.ModePolynomial.value_entire

end XuGap
