import LocalBounds.ParitySamples
/-! The unit and the scalar have separate physical meanings. Their
difference is the centered field on precisely the same compact tests. -/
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

def Compose.unitSample (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ) (one : V) : Prop :=
  ∀ f : hookTests.compact, M.smear (encode f) false one = (∫ x, (hookTests.val f x : ℂ)) • 1

def Compose.scalarSample (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ) (a : V) : Prop :=
  ∀ f : hookTests.compact, M.smear (encode f) false a = (M.fz (encode f)).scalar

theorem Compose.sample_center (h : sampleLabels M encode label) (ha : scalarSample M encode a)
    (ho : unitSample M encode one) (v : ℂ) (f : hookTests.compact) :
    (F.read g q.positive hookTests (label false (a - v • one)) f).act = scalarTest M encode v f := by
  rw [(h false _).2 f,map_sub,map_smul,ha f,ho f,smul_smul]
  rfl

theorem Compose.sample_vacuum (loc : F.Local g q.positive hookTests) (h : sampleLabels M encode label)
    (ha : scalarSample M encode a) (hv : (F.point (label false a)).form s.Ω s.Ω = v) :
    scalarVacuum M encode v := by
  let p := Packet.standard
  let f : hookTests.compact := ⟨Hook.mk p.p.f p.smooth,p.p.supp⟩
  have mass : (∫ x, (hookTests.val f x : ℂ)) = 1 := by
    change (∫ x, (p.p.f x : ℂ)) = 1
    rw [integral_complex_ofReal,p.p.mass,Complex.ofReal_one]
  refine ⟨f,mass,?_⟩
  let i := label false a
  let φ := F.build g q.positive hookTests loc
  have he : (F.read g q.positive hookTests i f).act = φ.smear i f := rfl
  have hc : (φ.point i).form s.Ω s.Ω = v :=
    ((F.point i).regular_fixed (le_refl (0:ℝ)) (s.fix le_rfl) (s.fix le_rfl)).trans hv
  have o (x : Spacetime) : m.move x s.Ω = s.Ω := Subtype.ext (ground_fixed g x)
  have eq := φ.weak i f s.Ω s.Ω
  rw [← ha f,← (h false a).2 f]
  rw [← he] at eq
  simpa only [o,hc,integral_mul_const,mass,one_mul] using eq

#print axioms XuGap.Compose.sample_center
#print axioms XuGap.Compose.sample_vacuum
end XuGap
