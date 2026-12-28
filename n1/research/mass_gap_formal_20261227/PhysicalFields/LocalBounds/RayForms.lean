import LocalBounds.RestoredMatrix
import LocalBounds.RawLimits
import LocalBounds.LaboratoryExpansion
/-! Unprojected, ordered matrix elements at two shrinking time
windows. Separate restoring powers may be used for M and N.
No reference to the projected output functions is required. -/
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
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
variable {n : Spatial} {j : ℝ} {p : Bool}

variable {Ω E₀ E₁ I W U J : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [FiniteDimensional ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {D₀ : AngularExpansion Ω E₀ E₁} {P : Separated I V} {S : DottedSpin V Z}
    {K : UnitGradient D₀ S P (Op H)} {fp : FinitePart}
    {R₀ : RotationFields V} {β : PointBoost R₀.q}
    {A' : RotationTests U} {φ : U →ₗ[ℂ] V →ₗ[ℂ] W}
    {shell : RotationShell R₀ A' φ J} {d : DottedFrame S z R₀.q}

variable {x₀ : ℕ → ℝ → physicalSite q z w} {n₀ : ℕ}

def Compose.radialForms (s : Sector D) (W : ℝ → ℕ → Ops D)
    (n : ℕ) (B₀ : WilsonWord (Op H)) : Prop :=
  ∀ t, 0 ≤ t → ∀ u v : D,
    Tendsto (fun j => ⟪u,(W t j).act v⟫_ℂ) atTop (𝓝 (graphValue s n (B₀.field t) u v))

def Compose.commonTail (F : PointFamily m Λ) (label : Bool → V → Λ)
    (W : ℝ → ℕ → Ops D) (B : ℝ → V) : Prop :=
  ∃ (n : ℕ) (b : ℝ → ℝ), Tendsto b atTop (𝓝 0) ∧ (∀ᶠ t in atTop, 0 ≤ b t) ∧
    formTail s W (fun t => sampleForm F label (B t)) n b

theorem Compose.raw_angular (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (hw : w 0 = 0) (hu : ‖w‖ = 1)
    (hx : siteComponents F ℓ v x₀) {B : ℝ → V}
    (tail : commonTail F label (rawU q ℓ v w) B) (he : 0 < e) :
    Tendsto (fun t => inwardU x₀ e t - readFromTests (samples_physical loc h) e (B t))
      atTop (𝓝 0) := by
  obtain ⟨n,b,hb,hp,small⟩ := tail
  exact form_limit small hb hp he (raw_mean_limit loc hw hu hx he)
    (fun t => sample_form_matrix loc h he (B t))

theorem Compose.raw_radial (loc : F.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1)
    (hx : siteComponents F ℓ v x₀) {B₀ : WilsonWord (Op H)}
    (raw : radialForms s (rawM q ℓ v w) n₀ B₀) (he : 0 < e) (t : ℝ) (ht : 0 ≤ t) :
    restoreBand s n₀ e (B₀.field t) = inwardM x₀ e t :=
  restore_from_core (raw t ht) he (raw_even_limit loc hw hu hx he t)

omit [FiniteDimensional ℂ E₀] [FiniteDimensional ℂ E₁] in
theorem Compose.raw_basis (loc : F.Local g q.positive hookTests) (hw : w 0 = 0) (hu : ‖w‖ = 1)
    (raw : ∀ u ∈ ({UniformGradient.north, UniformGradient.south} : Set Z),
      radialForms s (rawN q (frameLabels M label a one R v u w) v w) n₀ (K.ray u)) :
    basisExpansion M label a one v w K n₀ := by
  intro e he t ht u hU
  obtain ⟨X,lim⟩ := raw_offset_limit (q:=q) loc hw hu (frameLabels M label a one R v u w) v he.1 t
  have eq := restore_from_core (raw u hU t ht) he.1 lim
  rw [eq]
  exact lim.congr (raw_offset_pair M label a one R v u w e t)

#print axioms XuGap.Compose.raw_angular
#print axioms XuGap.Compose.raw_radial
#print axioms XuGap.Compose.raw_basis
end XuGap
