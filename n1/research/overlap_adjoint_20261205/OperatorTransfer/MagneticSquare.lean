import VacuumSquare
import XuGap.MagneticComparison

/-!
# Nonzero simple root in the specified physical sector

Use the same coefficient in the local relation and the neutral
comparison. The sign of the real scalar remains sector dependent.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H


open Compose
open scoped InnerProduct
variable {g : Generators m} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {M : PointMultiplet q.physical V τ} {encode : Hook.S → τ}
    {l : Λ} {v : ℂ}

open Spectral
open scoped ENNReal
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul
variable (T : SL2 → H ≃ₗᵢ[ℂ] H) (unit : ∀ v, T 1 v = v)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))

variable {a : Packet} {L : ℕ → Ops D} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

open UniformGradient
variable {Y I : Type} [AddCommGroup Y] [Module ℂ Y] {P₀ : Separated I Y}
    {S : DottedSpin Y Z} {fp : FinitePart} {ξ : ℂ}

variable {G₀ E₀ F₀ Y₀ I₀ J₀ α₀ : Type} [Group G₀] [MeasurableSpace G₀]
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [FiniteDimensional ℂ E₀]
    [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]
    [AddCommGroup Y₀] [Module ℂ Y₀] {l₀ : Filter α₀}
    {P₁ : Separated I₀ E₀} {P₂ : Separated J₀ F₀}
    {M₁ : MovingProbes P₁ l₀} {M₂ : MovingProbes P₂ l₀}
    {R₁ : NeutralRing G₀ E₀ F₀ Y₀} {m₁ : E₀ →ₗ[ℂ] ℂ}
    {X₀ K₀ : Type} [MeasurableSpace X₀] [TopologicalSpace X₀]
    [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀]
    {T₁ : SmoothPair X₀ K₀} {S₁ : MagneticScales} {u₁ : ℂ}
    {ι₀ : Type} {ν : Filter ι₀}
    {k₀ : ι₀ → (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) → ℂ}
    [ν.NeBot] [l₀.NeBot] [MeasurableMul G₀] [NormedSpace ℝ E₀] [NormedSpace ℝ F₀]

theorem simple_real_root {v ξ : ℂ} (h : v^2 = ξ) (hp : 0 < ξ.re) (hi : ξ.im = 0) :
    v.im = 0 ∧ v.re ^ 2 = ξ.re ∧ 2 * v ≠ 0 := by
  rw [← h,pow_two,Complex.mul_re] at hp
  rw [← h,pow_two,Complex.mul_im] at hi
  have hr : v.re ≠ 0 := by
    intro eq
    rw [eq] at hp
    nlinarith [sq_nonneg v.im]
  have he : v.im = 0 := (mul_eq_zero.mp (show v.re * v.im = 0 by nlinarith)).resolve_left hr
  refine ⟨he,?_,mul_ne_zero (by norm_num) ?_⟩
  · rw [← h,pow_two,pow_two,Complex.mul_re,he,zero_mul,sub_zero]
  · exact fun eq => hr (by rw [eq,Complex.zero_re])

include unit mul strong motion in
theorem magnetic_square (h : ∀ f : hookTests.compact,
    (P.read g q.positive hookTests l f).act = scalarTest M encode (scalar_vacuum M encode a) f)
    (prob : IsProbabilityMeasure μ)
    (matchScalar : scalarReading M encode a μ P₀ S fp ξ)
    (mag : MagneticComparison R₁ M₁ M₂ m₁ ξ S₁ T₁ u₁ ν k₀) :
    let v := scalar_vacuum M encode a
    v^2 = ξ ∧ ξ ≠ 0 ∧ 2*v ≠ 0 ∧ v.im = 0 ∧
      u₁ = v^2 * (S₁.profiles T₁:ℂ) ∧
      0 < S₁.numerator T₁ / (S₁.upper * S₁.profiles T₁) ∧
      S₁.numerator T₁ / (S₁.upper * S₁.profiles T₁) ≤ v.re^2 := by
  intro v
  have he : v^2 = ξ := vacuum_square T unit mul strong motion h prob matchScalar
  obtain ⟨hl,hi⟩ := mag.lower
  have hp := div_pos (S₁.numerator_pos T₁) (mul_pos S₁.hu
    (S₁.profiles_pos T₁ mag.integral.integrable_f mag.integral.integrable_g))
  have hx := hp.trans_le hl
  obtain ⟨hv,hr,hn⟩ := simple_real_root he hx hi
  refine ⟨he,?_,hn,hv,?_,hp,hl.trans_eq hr.symm⟩
  · exact fun hz => hx.ne' (by rw [hz,Complex.zero_re])
  · rw [he,mag.identify]

#print axioms XuGap.EnergyUnits.simple_real_root
#print axioms XuGap.EnergyUnits.magnetic_square
end EnergyUnits
end XuGap
