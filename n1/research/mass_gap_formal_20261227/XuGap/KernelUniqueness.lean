import XuGap.KernelCoordinates

/-!
# The true angular inputs span the constant and every finite mode
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

attribute [local instance] angularHilbert_finite
variable {d m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem sphereInput_scalar {L M : ModeInput d →ₗ[ℂ] ℂ}
    (h : ∀ ω, L (sphereInput d ω) = M (sphereInput d ω)) (p : ModeInput d) :
    L p = M p := by
  let A := cartesianModes d
  have a (k : AngleTest) : L (A.shape k) = M (A.shape k) := by
    rw [← A.shape_test k,← A.shape_test k]
    exact integral_congr_ae (Eventually.of_forall fun ω => congrArg (k ω * ·) (h ω))
  obtain ⟨c,f⟩ := p
  have b : (c,f) = c • A.shape 1 + A.shape (A.val f) := by
    rw [A.constant,A.direction]
    simp
  rw [b,map_add,map_add,map_smul,map_smul,a,a]

theorem sphereInput_ext {L M : ModeInput d →ₗ[ℂ] V}
    (h : ∀ ω, L (sphereInput d ω) = M (sphereInput d ω)) : L = M := by
  apply LinearMap.ext
  intro p
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro k
  rw [map_sub,sub_eq_zero]
  exact sphereInput_scalar (L := k.comp L) (M := k.comp M) (fun ω => congrArg k (h ω)) p

def angularPolynomial (v : AngleIndex d → V) : ModeInput d →ₗ[ℂ] V :=
  ∑ i, (monomialReader i).smulRight (v i)

theorem angularPolynomial_read (v : AngleIndex d → V) (ω : UnitSphere₃) :
    angularPolynomial v (sphereInput d ω) = ∑ i, indexedMonomial d i ω • v i := by
  simp only [angularPolynomial,LinearMap.sum_apply,LinearMap.smulRight_apply,monomialReader_apply]

theorem angularPolynomial_unique {v w : AngleIndex d → V}
    (h : ∀ ω, (∑ i, indexedMonomial d i ω • v i) = ∑ i, indexedMonomial d i ω • w i) :
    angularPolynomial v = angularPolynomial w := by
  apply sphereInput_ext
  intro ω
  rw [angularPolynomial_read,angularPolynomial_read,h]

#print axioms XuGap.sphereInput_scalar
#print axioms XuGap.sphereInput_ext
#print axioms XuGap.angularPolynomial_read
#print axioms XuGap.angularPolynomial_unique

end XuGap
