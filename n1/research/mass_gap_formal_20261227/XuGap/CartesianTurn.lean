import XuGap.AngularCoupling

/-!
# Velocity covariance at real Euclidean rotations

The Cartesian matrix is expressed in the continued coordinates.
The only covariance input here concerns ordinary rotation speeds.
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
variable {A} {T : Module.End ℂ E} (U : HarmonicTurn A T)
variable {M : Fin 4 → Fin 4 → ℂ}

def HarmonicTurn.onVectors (M : Fin 4 → Fin 4 → ℂ) :=
  ∀ i j (ω : UnitSphere₃),
    (∑ k, M j k * (wickHalf 0 k * (G.speed i ω.val k : ℂ))) =
      ∑ a, U.adj a i * (wickHalf 0 j * (G.speed a (U.rot ω.val) j : ℂ))

variable (e : U.onVectors M)

include e in
omit [FiniteDimensional ℂ E] in
theorem HarmonicTurn.onTests (f : E) (i : α) (j : Fin 4) (ω : UnitSphere₃) :
    (∑ k, M j k * A.velocityTest i k f ω) =
    ∑ a, U.adj a i * A.velocityTest a j (T f) (sphereTurn U.rot ω) := by
  have h := congrArg (fun x => A.val f ω * x) (e i j ω)
  simp only [Finset.mul_sum] at h
  simp only [AngleModes.velocityTest,LinearMap.coe_mk,AddHom.coe_mk,
    SphereFlows.probe_apply,U.test]
  change _ = ∑ a, U.adj a i * (wickHalf 0 j * (A.val f ω * ↑(G.speed a (U.rot ω.val) j)))
  refine Eq.trans ?_ (h.trans ?_)
  · apply Finset.sum_congr rfl
    intro k _
    ring
  apply Finset.sum_congr rfl
  intro a _
  ring

include e in
theorem HarmonicTurn.coupling (f : E) (i : α) (j : Fin 4) :
    (∑ k, M j k • modeLift T (A.couple i k f)) =
    ∑ a, U.adj a i • A.couple a j (T f) := by
  have b : modeLift T (A.project (∑ k, M j k • A.velocityTest i k f)) =
      A.project (∑ a, U.adj a i • A.velocityTest a j (T f)) := by
    apply U.transform
    intro ω
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    exact (U.onTests e f i j ω).symm
  simpa only [AngleModes.couple,LinearMap.comp_apply,map_sum,map_smul] using b

include e in
theorem HarmonicTurn.shift (f : E) (j : Fin 4) :
    (∑ k, M j k • modeLift T (A.shift f k)) = A.shift (T f) j := by
  simp only [A.shift_eq,A.shift_apply,map_sum,Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [U.coupling e]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← U.green,← U.reverse]
  simp only [map_sum,map_smul]

#print axioms XuGap.HarmonicTurn.onTests
#print axioms XuGap.HarmonicTurn.coupling
#print axioms XuGap.HarmonicTurn.shift

end XuGap
