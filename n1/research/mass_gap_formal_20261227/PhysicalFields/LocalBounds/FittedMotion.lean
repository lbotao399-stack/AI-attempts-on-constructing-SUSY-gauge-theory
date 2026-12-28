import LocalBounds.FittedSpin
import LocalBounds.AngularMeasurements
/-! Build the angular motion from a scalar equation in separated
spectators. The one-form coefficients can be normalized without
changing either side of the measured motion or any finite part. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P : Separated I V}
    {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {z : Z} {poly : tensorOrbits A} {hz : direction z 0 = 1}

variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace Ω] {D : AngularExpansion Ω E B}
    {w : Ω} {p q : Module.End ℂ V} {Q L : I → I}

def Compose.compactReadings (poly : tensorOrbits A) (hz : direction z 0 = 1)
    (d : B →ₗ[ℂ] E) (e : E) (P : Separated I V) (H : modeTests I B) : Prop :=
  ∃ (U : Circle →* (B ≃ₗᵢ[ℂ] B)) (R : Circle →* (E ≃ₗᵢ[ℂ] E)),
    (∀ r b, d (U r b) = R r (d b)) ∧ (∀ r, R r e = e) ∧
    ∀ t : ℝ, angularTestTransform P (modeAt H) (complexLab poly hz (imagAngle t))
      (fun b => U (Circle.exp t) b) (Complex.exp (imagAngle t * 2))

omit [FiniteDimensional ℂ B] in
theorem Compose.mode_linear (H : modeTests I B) : angularTestLinear (modeAt H) := by
  constructor
  · intro u v j
    simp [modeAt]
  · intro c u j
    simp [modeAt,smul_eq_mul]

theorem Compose.fitted_motion {N : AngularWord P (B × Z)} {T S H : modeTests I B}
    {U : modeTests I E} (n : N.test = spinAt T S) (u : basisFit P U) (h : basisFit P H)
    (hp : ∀ i x, P.eval i (p x) = P.eval (L i) x)
    (hq : ∀ i x, P.eval i (q x) = P.eval (Q i) x)
    (move : ∀ b j, ∀ᶠ t in atTop, U j t (D.d b) =
      spinAt T S (b,z) (L j) t + H (Q j) t b)
    (cov : compactReadings poly hz D.d (D.ev w) P H) :
    ∃ G : AngularMotion D N z p q, G.U.test = modeAt U ∧ G.M.test = modeAt H ∧
       ∃ J : B →ₗ[ℂ] (Fin G.M.n → V), (∀ b k, G.M.field b k = J b k) ∧
         circularTensor poly hz D.d (D.ev w) J := by
  obtain ⟨W,hu⟩ := fitted_linear U u
  obtain ⟨M,hm⟩ := fitted_linear H h
  have r : ∀ b j, W.test (D.d b) j =ᶠ[atTop] N.test (b,z) (L j) + M.test b (Q j) := by
    rw [hu,hm,n]
    exact move
  let G : AngularMotion D N z p q := ⟨W,M,L,Q,hp,hq,r⟩
  have a : angularMeasurements poly hz D.d (D.ev w) P G.M.test := by
    change angularMeasurements poly hz D.d (D.ev w) P M.test
    rw [hm]
    exact ⟨mode_linear H,cov⟩
  exact ⟨reducedMotion G,hu,hm,measured_coefficients G a⟩

#print axioms XuGap.Compose.mode_linear
#print axioms XuGap.Compose.fitted_motion
end XuGap
