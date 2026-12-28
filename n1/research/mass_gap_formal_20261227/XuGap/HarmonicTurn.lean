import XuGap.OrderedCurl

/-!
# A change of orthonormal rotation generators

The motion on the harmonic space and the adjoint matrix on
the generators refer to a real isometry of the Euclidean sphere.
No transformation of the Poisson solution is assumed.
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
variable [Fintype α]

def modeLift (T : Module.End ℂ E) : Module.End ℂ (ℂ × E) :=
  LinearMap.prodMap LinearMap.id T

omit [FiniteDimensional ℂ E] in
theorem modeLift_apply (T : Module.End ℂ E) (p : ℂ × E) : modeLift T p = (p.1,T p.2) := rfl

structure HarmonicTurn (A : AngleModes ρ G E) (T : Module.End ℂ E) where
  rot : Momentum ≃ₗᵢ[ℝ] Momentum
  move : ∀ ω, T (A.eval ω) = A.eval (sphereTurn rot ω)
  test : ∀ f ω, A.val (T f) (sphereTurn rot ω) = A.val f ω
  adj : α → α → ℂ
  forward : ∀ i f, T (A.D i f) = ∑ a, adj a i • A.D a (T f)
  reverse : ∀ a f, (∑ i, adj a i • T (A.D i f)) = A.D a (T f)

variable {A} {T : Module.End ℂ E} (U : HarmonicTurn A T)

include U in
omit [FiniteDimensional ℂ E] in
theorem HarmonicTurn.energy (f : E) : T (A.energy f) = A.energy (T f) := by
  simp only [AngleModes.energy,LinearMap.neg_apply,LinearMap.sum_apply,
    LinearMap.comp_apply,map_neg,map_sum]
  congr 1
  have k (i : α) := U.forward i (A.D i f)
  simp_rw [k]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simpa only [map_smul,map_sum] using congrArg (A.D a) (U.reverse a f)

include U in
theorem HarmonicTurn.green (f : E) : T (A.green f) = A.green (T f) :=
  A.energy_injective (by rw [← U.energy,A.invert,A.invert])

#print axioms XuGap.modeLift_apply
#print axioms XuGap.HarmonicTurn.energy
#print axioms XuGap.HarmonicTurn.green

end XuGap
