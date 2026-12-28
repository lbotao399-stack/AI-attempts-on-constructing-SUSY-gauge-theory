import XuGap.CoordinateFrame
import XuGap.ModePolynomial

/-!
# Cartesian monomials and the extra coordinate in a displacement
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
namespace XuGap
attribute [local instance] sphere_compact

variable {n m : ℕ} {D : Submodule ℂ AngleTest}

def angleCoord (j : Fin 4) : AngleTest :=
  ⟨fun ω => (ω.val j:ℂ),Complex.continuous_ofReal.comp
    ((EuclideanSpace.proj j : Momentum →L[ℝ] ℝ).continuous.comp continuous_subtype_val)⟩

def angleMonomial (σ : Fin m → Fin 4) : AngleTest :=
  ∏ i, angleCoord (σ i)

theorem angleMonomial_apply (σ : Fin m → Fin 4) (ω : UnitSphere₃) :
    angleMonomial σ ω = ∏ i, (ω.val (σ i):ℂ) := by
  simp only [angleMonomial,ContinuousMap.prod_apply]
  rfl

def ReadsDegree (n : ℕ) (D : Submodule ℂ AngleTest) :=
  ∀ (m : ℕ), m ≤ n → ∀ σ : Fin m → Fin 4, angleMonomial σ ∈ D

theorem ReadsDegree.one (h : ReadsDegree n D) : (1:AngleTest) ∈ D := by
  simpa [angleMonomial] using h 0 (Nat.zero_le _) Fin.elim0

theorem ReadsDegree.next (h : ReadsDegree (n+1) D) (a : m ≤ n) (σ : Fin m → Fin 4)
    (j : Fin 4) : angleMonomial σ * angleCoord j ∈ D := by
  have b := h (m+1) (Nat.succ_le_succ a) (Fin.cons j σ)
  simpa only [angleMonomial,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_comm] using b

#print axioms XuGap.angleMonomial_apply
#print axioms XuGap.ReadsDegree.one
#print axioms XuGap.ReadsDegree.next

end XuGap
