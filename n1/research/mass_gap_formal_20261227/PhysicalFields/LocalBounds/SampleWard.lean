import LocalBounds.ParitySamples
import LocalBounds.CompactWard
/-! If the represented field space covers the generating labels, the
graded Ward relation follows from hQ and hbar on each actual smear. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}

def Compose.sampleCover (M : PointMultiplet q.physical V τ)
    (encode : Hook.S → τ) : Prop :=
  ∀ i : Λ, ∃ x : V, ∀ f : hookTests.compact,
    (F.read g q.positive hookTests i f).act = M.smear (encode f) (F.parity i) x

def Compose.realVariation (M : PointMultiplet q.physical V τ) (z w : ℂ) (x : V) : V :=
  descentPhase⁻¹ • ((z • M.Q 0 x + w • M.Q 1 x) +
    (conj z • M.bar 0 x + conj w • M.bar 1 x))

theorem Compose.sample_change (M : PointMultiplet q.physical V τ)
    (z w : ℂ) (x : V) (p : Bool) (f : τ) :
    M.smear f (!p) (realVariation M z w x) =
      D3.realCharge q.physical z w * M.smear f p x -
        Continuum.sign p • (M.smear f p x * D3.realCharge q.physical z w) := by
  have var : M.smear f (!p) (realVariation M z w x) =
      descentPhase⁻¹ • rotatedAction (D3.realCharge q.physical z w) p (M.smear f p x) := by
    simp only [realVariation,map_smul,map_add,M.hQ,M.hbar,Bool.not_not]
    congr 1
    cases p <;> simp only [Superalgebra.undotted,Superalgebra.dotted,D3.realCharge,rotatedAction,
      LinearMap.smul_apply,gradedAction_even,gradedAction_odd,add_mul,mul_add,
      smul_mul_assoc,mul_smul_comm] <;> module
  have phase : descentPhase ≠ 0 := Complex.exp_ne_zero _
  rw [var,rotatedAction,LinearMap.smul_apply,inv_smul_smul₀ phase]
  cases p
  · rw [gradedAction_even,show Continuum.sign false = (1:ℂ) from rfl,one_smul]
  · rw [gradedAction_odd,show Continuum.sign true = (-1:ℂ) from rfl]
    apply LinearMap.ext
    intro u
    simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply]
    module

theorem Compose.sample_variations (h : sampleLabels M encode label)
    (cover : sampleCover M encode) : smearVariations F q := by
  intro i z w
  obtain ⟨x,hx⟩ := cover i
  refine ⟨label (!(F.parity i)) (realVariation M z w x),fun f => ?_⟩
  rw [(h _ _).2 f,sample_change,hx f]

#print axioms XuGap.Compose.sample_change
#print axioms XuGap.Compose.sample_variations
end XuGap
