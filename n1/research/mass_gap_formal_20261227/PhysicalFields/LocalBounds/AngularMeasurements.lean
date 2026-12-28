import LocalBounds.WilsonLaws
import LocalBounds.CircularTensor
/-! A covariance law for separated angular measurements. Only
the unitary rotation of the Euclidean test spaces and its effect
on measured scalar functions are inputs. Each spectator may have
its own rotated spectator and its own small scalar error. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {A : SL2 →* (V ≃ₗ[ℂ] V)}
    {x y : V} {f g : ℂ → V} {z : Z}

variable {E B : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {d : B →ₗ[ℂ] E} {w : E} {F : B →ₗ[ℂ] V}

variable {ι : Type} {P : Separated ι V} {poly : tensorOrbits A} {hz : direction z 0 = 1}

def Compose.angularMeasurements (poly : tensorOrbits A) (hz : direction z 0 = 1)
    (d : B →ₗ[ℂ] E) (w : E) (P : Separated ι V) (T : B → ι → ℝ → ℂ) : Prop :=
  angularTestLinear T ∧
  ∃ (L : Circle →* (B ≃ₗᵢ[ℂ] B)) (R : Circle →* (E ≃ₗᵢ[ℂ] E)),
    (∀ r b, d (L r b) = R r (d b)) ∧ (∀ r, R r w = w) ∧
    ∀ t : ℝ, angularTestTransform P T (complexLab poly hz (imagAngle t))
      (fun b => L (Circle.exp t) b) (Complex.exp (imagAngle t * 2))

omit [FiniteDimensional ℂ B] in
theorem Compose.measured_circular (M : AngularWord P B)
    (a : angularMeasurements poly hz d w P M.test) :
    circularTensor poly hz d w (reducedTable M a.1) := by
  obtain ⟨L,R,e,f,h⟩ := a.2
  exact ⟨L,R,e,f,fun t b k => reduced_transform a.1 (h t) b k⟩

variable {Ω : Type} [MeasurableSpace Ω] {D : AngularExpansion Ω E B}
    {N : AngularWord P (B × Z)} {p q : Module.End ℂ V} {w₀ : Ω}

def Compose.reducedMotion (G : AngularMotion D N z p q) : AngularMotion D N z p q where
  U := G.U
  M := reducedWord G.M
  T := G.T
  Q := G.Q
  hp := G.hp
  hq := G.hq
  motion := G.motion

omit [FiniteDimensional ℂ B] in
theorem Compose.measured_coefficients (G : AngularMotion D N z p q)
    (a : angularMeasurements poly hz D.d (D.ev w₀) P G.M.test) :
    ∃ J : B →ₗ[ℂ] (Fin (reducedMotion G).M.n → V),
      (∀ b k, (reducedMotion G).M.field b k = J b k) ∧
      circularTensor poly hz D.d (D.ev w₀) J :=
  ⟨reducedTable G.M a.1,fun _ _ => rfl,measured_circular G.M a⟩

omit [FiniteDimensional ℂ B] in
theorem Compose.measured_finite_part (G : AngularMotion D N z p q) (fp : FinitePart) (b : B) :
    (reducedMotion G).M.part fp b = G.M.part fp b := reduced_part G.M fp b

#print axioms XuGap.Compose.measured_circular
#print axioms XuGap.Compose.measured_coefficients
#print axioms XuGap.Compose.measured_finite_part
end XuGap
