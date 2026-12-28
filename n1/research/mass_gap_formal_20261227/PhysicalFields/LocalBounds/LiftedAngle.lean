import LocalBounds.CompactComparison
import LocalBounds.FittedMotion
/-! The angular primitive only uses the canonical lifted one-form.
A scalar angle test at that form determines its weight and its
central character by continuation. -/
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

def Compose.angleTest (P : Separated I V) (T : I → ℝ → ℂ)
    (poly : tensorOrbits A) (hz : direction z 0 = 1) : Prop :=
  ∃ᶠ t in 𝓝[≠] (0 : ℝ), ∀ j, ∃ j',
    (∀ b, P.eval j (complexLab poly hz (imagAngle t) b) = P.eval j' b) ∧
    Tendsto (fun s => T j' s - Complex.exp (imagAngle t * 2) * T j s) atTop (𝓝 0)

theorem Compose.column_angle {T : I → ℝ → ℂ} (a : angleTest P T poly hz)
    {W : AngularWord P Unit} (e : W.test () = T) (k : Fin W.n) (u : ℂ) :
    complexLab poly hz u (reduceFields W.c (W.field ()) k) =
      Complex.exp (u * 2) • reduceFields W.c (W.field ()) k := by
  refine angle_accumulation (complex_lab_entire poly hz _)
    (entire_mul (entire_exponent 2) (entire_const _)) (a.mono ?_) u
  intro t h
  apply P.detects
  intro j
  obtain ⟨j',eq,s⟩ := h j
  have p := weak_word W () j'
  have q := weak_word W () j
  rw [e] at p q
  have v := weak_detect p (weak_multiple q (Complex.exp (imagAngle t * 2))) s
  rw [eq,map_smul,reduce_evaluation,reduce_evaluation,v,map_smul,Pi.smul_apply]

variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {D₀ : AngularExpansion Ω E B} {w : Ω}

theorem Compose.angle_of_compact {H : modeTests I B}
    (a : compactReadings poly hz D₀.d (D₀.ev w) P H) :
    angleTest P (modeAt H (D₀.lift w)) poly hz := by
  obtain ⟨L,R,chain,fixed,trans⟩ := a
  refine Frequently.of_forall fun t j => ?_
  let r := Circle.exp t
  have adj (b : B) : D₀.d (LinearMap.adjoint (L r).toLinearEquiv.toLinearMap b) =
      (R r).symm.toLinearEquiv.toLinearMap (D₀.d b) := by
    rw [unitary_adjoint]
    apply (R r).injective
    change R r (D₀.d ((L r).symm b)) = R r ((R r).symm (D₀.d b))
    rw [← chain,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  have c : L (Circle.exp t) (D₀.lift w) = D₀.lift w :=
    D₀.stabilizer w (L r).toLinearEquiv.toLinearMap (R r).toLinearEquiv.toLinearMap
      (R r).symm.toLinearEquiv.toLinearMap (chain r) adj (fixed r)
  obtain ⟨j',e,s⟩ := trans t j
  exact ⟨j',e,by simpa only [c] using s (D₀.lift w)⟩

#print axioms XuGap.Compose.column_angle
#print axioms XuGap.Compose.angle_of_compact
end XuGap
