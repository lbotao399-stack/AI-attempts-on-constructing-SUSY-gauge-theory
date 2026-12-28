import XuGap.SphereGradient
import XuGap.PairValue

/-!
# The Euclidean angular measure and its tested moments

Normalize the rotation-invariant surface measure to mass one. Use
continuous two-site correlators on each sufficiently small sphere.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def sphereTurn (g : Momentum ≃ₗᵢ[ℝ] Momentum) (ω : UnitSphere₃) : UnitSphere₃ :=
  ⟨g ω.val,(g.norm_map _).trans ω.property⟩

structure SphereLaw where
  μ : Measure UnitSphere₃
  prob : IsProbabilityMeasure μ
  rotate : ∀ g, MeasurePreserving (sphereTurn g) μ μ

abbrev AngleTest := C(UnitSphere₃,ℂ)

theorem sphere_compact : CompactSpace UnitSphere₃ := by
  apply isCompact_iff_compactSpace.mp
  have e : {w : Momentum | ‖w‖ = 1} = Metric.sphere (0 : Momentum) 1 := by
    ext
    simp [Metric.mem_sphere]
  change IsCompact {w : Momentum | ‖w‖ = 1}
  rw [e]
  exact isCompact_sphere _ _

variable (D : SphereLaw)

theorem SphereLaw.integrable {E : Type} [NormedAddCommGroup E] {f : UnitSphere₃ → E}
    (h : Continuous f) : Integrable f D.μ := by
  letI := D.prob
  letI := sphere_compact
  letI : OpensMeasurableSpace UnitSphere₃ :=
    Subtype.opensMeasurableSpace {w : Momentum | ‖w‖ = 1}
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def SphereLaw.moment (g : AngleTest) : AngleTest →ₗ[ℂ] ℂ where
  toFun f := ∫ w, g w * f w ∂D.μ
  map_add' f h := by
    simp only [ContinuousMap.add_apply,mul_add]
    exact integral_add (D.integrable (g.continuous.mul f.continuous))
      (D.integrable (g.continuous.mul h.continuous))
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm _ c,integral_const_mul]

theorem SphereLaw.average (f : AngleTest) : D.moment 1 f = ∫ w, f w ∂D.μ := by
  simp [moment]

abbrev SpherePair (V : Type) [AddCommGroup V] [Module ℂ V] :=
  V →ₗ[ℂ] V →ₗ[ℂ] AngleTest

def SphereLaw.pair (g : AngleTest) (L : SpherePair V) : PairValue V :=
  L.compr₂ (D.moment g)

theorem SphereLaw.pair_apply (g : AngleTest) (L : SpherePair V) (v w : V) :
    D.pair g L v w = D.moment g (L v w) := rfl

#print axioms XuGap.sphere_compact
#print axioms XuGap.SphereLaw.integrable
#print axioms XuGap.SphereLaw.average
#print axioms XuGap.SphereLaw.pair_apply

end XuGap
