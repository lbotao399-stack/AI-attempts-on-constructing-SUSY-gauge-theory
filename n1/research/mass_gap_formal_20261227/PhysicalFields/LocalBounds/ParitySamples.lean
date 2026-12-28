import LocalBounds.OriginRead
/-! Read both parity pieces from one map of fields into the physical
labels. The label is chosen before any spacetime test or energy scale. -/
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

def Compose.sampleLabels (M : PointMultiplet q.physical V τ)
    (encode : Hook.S → τ) (label : Bool → V → Λ) : Prop :=
  ∀ p x, F.parity (label p x) = p ∧ ∀ f : hookTests.compact,
    (F.read g q.positive hookTests (label p x) f).act = M.smear (encode f) p x

theorem Compose.samples_physical (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) :
    physicalSmears (F.build g q.positive hookTests loc) M encode := by
  let φ := F.build g q.positive hookTests loc
  intro x
  have piece (p : Bool) : (fun f : hookTests.compact => M.smear (encode f) p x) ∈
      compactSpan φ := by
    refine Submodule.subset_span ⟨label p x,funext fun f => ?_⟩
    exact (h p x).2 f
  exact (compactSpan φ).add_mem (piece false) (piece true)

theorem Compose.sample_even (h : sampleLabels M encode label)
    (zero : ∀ f : hookTests.compact, M.smear (encode f) true x = 0) :
    evenTag M encode x := by
  refine ⟨label false x,(h false x).1,fun f => ?_⟩
  rw [D1.tested,zero,add_zero]
  exact (h false x).2 f

theorem Compose.sample_current (h : sampleLabels M encode label) (c : ℂ) :
    evenTag M encode (D1.mix (bar (1,c)) (D1.jz M (1,c))) := by
  apply sample_even h
  intro f
  simp [D1.mix,D1.jz,M.hJ]

theorem Compose.sample_quartic (h : sampleLabels M encode label)
    (rot : primitiveTensor M R encode B) (c : ℂ) :
    evenTag M encode (B (fourDotted (1,c))) := by
  let z := chartSpin c
  have hz : det z (perp z) = 1 := axis_companion (chart_normalized c)
  let d : ℂ := (Real.sqrt (BoostCover.den c) : ℂ)
  have nz : d ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (BoostCover.den_pos c)).ne'
  have eq : d • z = ((1,c) : UniformGradient.Z) := by
    change d • (((Real.sqrt (BoostCover.den c))⁻¹ : ℝ) : ℂ) • ((1,c) : UniformGradient.Z) = _
    rw [Complex.ofReal_inv,smul_inv_smul₀ nz]
  let b := d^4 • R (spinTurn z hz) M.Bstar
  refine ⟨label false b,(h false b).1,fun f => ?_⟩
  rw [(h false b).2 f,← eq,four_scale,map_smul]
  rw [map_smul,rot z hz f]
  change _ = PhysicalHook.test M (encode f) (d^4 • B (fourDotted z))
  rw [map_smul]
  rfl

theorem Compose.sample_odd (h : sampleLabels M encode label) (p : Probe L) :
    oddTag M encode p (label true (diag (odd M) p.spinor)) := by
  refine ⟨fun f => ?_,(h true _).1⟩
  rw [(h true _).2 f,← null_tested M (encode f) p.spinor,D1.tested,
    null_odd M p.spinor (encode f),zero_add]

#print axioms XuGap.Compose.samples_physical
#print axioms XuGap.Compose.sample_even
#print axioms XuGap.Compose.sample_current
#print axioms XuGap.Compose.sample_quartic
#print axioms XuGap.Compose.sample_odd
end XuGap
