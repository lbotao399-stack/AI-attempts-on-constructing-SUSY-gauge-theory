import XuGap.KernelCoordinates

/-!
# Independent radial functions separate all rows of a finite tensor table

One may choose a basis of the finite-dimensional space of radial germs.
There is no topology on the algebraic output field space.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

attribute [local instance] angularHilbert_finite
variable {d m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

variable {n : ℕ} {c : Fin n → ℝ → ℂ}

theorem output_ext {v w : V} (h : ∀ k : V →ₗ[ℂ] ℂ, k v = k w) : v = w := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro k
  rw [map_sub,h,sub_self]

def RadialBasis (c : Fin n → ℝ → ℂ) : Prop :=
  ∀ b : Fin n → ℂ, (∀ᶠ t in atTop, ∑ j, c j t * b j = 0) → ∀ j, b j = 0

theorem RadialBasis.separate (h : RadialBasis c) {v w : Fin n → V}
    (e : ∀ᶠ t in atTop, ∑ j, c j t • v j = ∑ j, c j t • w j) (j : Fin n) :
    v j = w j := by
  apply output_ext
  intro k
  apply sub_eq_zero.mp
  apply h (fun i => k (v i) - k (w i)) _ j
  filter_upwards [e] with t he
  have a := congrArg k he
  simp only [map_sum,map_smul,smul_eq_mul] at a
  simp only [mul_sub,Finset.sum_sub_distrib,a,sub_self]

#print axioms XuGap.output_ext
#print axioms XuGap.RadialBasis.separate

end XuGap
