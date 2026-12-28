import LocalBounds.SlotQuotient
import LocalBounds.ScalarLabel
/-! A quotient label may be a different index. Its compact readings,
and hence its regular point form, agree with the original representative. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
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
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}

def Compose.quotientLabels (K : Submodule ℂ V) (label : Bool → V → Λ) :
    Bool → (V ⧸ K) → Λ :=
  fun p b => label p (Function.surjInv K.mkQ_surjective b)

theorem Compose.quotient_samples (h : sampleLabels M encode label) :
    sampleLabels (F:=F) (compactMultiplet M encode) compactProbe
      (quotientLabels (compactKernel M encode) label) := by
  intro p b
  let K := compactKernel M encode
  let x := Function.surjInv K.mkQ_surjective b
  have eq : K.mkQ x = b := Function.rightInverse_surjInv K.mkQ_surjective b
  refine ⟨(h p x).1,fun f => ?_⟩
  change (F.read g q.positive hookTests (label p x) f).act = _
  rw [(h p x).2 f,compact_probe_eq,←eq]
  rfl

theorem Compose.quotient_read (h : sampleLabels M encode label) (p : Bool) (b : V)
    (f : hookTests.compact) :
    (F.read g q.positive hookTests
      (quotientLabels (compactKernel M encode) label p ((compactKernel M encode).mkQ b)) f).act =
      (F.read g q.positive hookTests (label p b) f).act := by
  rw [((quotient_samples h) p _).2 f,(h p b).2 f,compact_probe_eq,compact_apply]

theorem Compose.quotient_form (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (p : Bool) (b : V) (u v : D) :
    (F.point (quotientLabels (compactKernel M encode) label p
      ((compactKernel M encode).mkQ b))).form u v = (F.point (label p b)).form u v := by
  refine tendsto_nhds_unique
    (weak_label (q:=q) reg loc Packet.standard _ u v)
    ((weak_label (q:=q) reg loc Packet.standard _ u v).congr' ?_)
  filter_upwards with i
  rw [quotient_read h]

theorem Compose.quotient_cover (h : sampleCover M encode) :
    sampleCover (F:=F) (compactMultiplet M encode) compactProbe := by
  intro i
  obtain ⟨b,hb⟩ := h i
  refine ⟨(compactKernel M encode).mkQ b,fun f => ?_⟩
  rw [compact_probe_eq,compact_apply,hb f]

theorem Compose.quotient_scalar (ha : scalarSample M encode a) :
    scalarSample (compactMultiplet M encode) compactProbe ((compactKernel M encode).mkQ a) := by
  intro f
  rw [compact_probe_eq]
  exact ha f

theorem Compose.quotient_unit (ho : unitSample M encode one) :
    unitSample (compactMultiplet M encode) compactProbe ((compactKernel M encode).mkQ one) := by
  intro f
  rw [compact_probe_eq]
  exact ho f

#print axioms XuGap.Compose.quotient_samples
#print axioms XuGap.Compose.quotient_read
#print axioms XuGap.Compose.quotient_form
#print axioms XuGap.Compose.quotient_cover
#print axioms XuGap.Compose.quotient_scalar
#print axioms XuGap.Compose.quotient_unit
end XuGap
