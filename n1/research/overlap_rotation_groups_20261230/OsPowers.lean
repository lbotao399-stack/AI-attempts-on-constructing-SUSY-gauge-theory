import OsGeneratorPowers

/-!
# The unitary orbit determines the generator and its repeated action
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


theorem orbit_powers : PowersClaim := by
  intro H _ _ V J h n
  induction n with
  | zero =>
    intro v s
    rw [iteratedDeriv_zero,pow_zero,pow_zero,one_smul,Module.End.one_apply]
  | succ n ih =>
    intro v s
    have q : iteratedDeriv n (fun t => V t v) =
        (fun t => Complex.I ^ n • V t ((J^n) v)) := funext (ih v)
    rw [iteratedDeriv_succ,q,((h.derivative ((J^n) v) s).const_smul (Complex.I ^ n)).deriv,
      smul_smul,← pow_succ,pow_succ' J,Module.End.mul_apply]

theorem generator_unique : UniqueGeneratorClaim := by
  intro H _ _ V J K p q
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply (V 0).injective
  exact (smul_right_injective H Complex.I_ne_zero)
    ((p.derivative v 0).unique (q.derivative v 0))

#print axioms OsReflection.orbit_powers
#print axioms OsReflection.generator_unique
end OsReflection
