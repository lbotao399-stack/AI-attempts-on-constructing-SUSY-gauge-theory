import LocalBounds.BandRemainder
/-! Match the measured equations on fixed energy cuts with the
three operator readings used by the laboratory theorem. The N and U
laws are only tested up to the unit cut. M is needed at every height. -/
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

theorem Compose.angular_cut_iff (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (hw : w 0 = 0) (hu : ‖w‖ = 1)
    (hx : siteComponents F ℓ v x₀) (B : ℝ → V) (he : 0 < e) :
    bandRemainder s he (rawU q ℓ v w) (fun t => sampleForm F label (B t)) ↔
    Tendsto (fun t => inwardU x₀ e t - readFromTests (samples_physical loc h) e (B t))
      atTop (𝓝 0) :=
  band_remainder_iff he (raw_mean_limit loc hw hu hx he)
    (fun t => sample_form_matrix loc h he (B t))

theorem Compose.radial_cut_iff (loc : F.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1)
    (hx : siteComponents F ℓ v x₀) (B : WilsonWord (Op H)) (he : 0 < e) :
    bandRestored s he (rawM q ℓ v w) n₀ B.field ↔
    ∀ t, 0 ≤ t → restoreBand s n₀ e (B.field t) = inwardM x₀ e t :=
  band_restored_iff he (fun t _ => raw_even_limit loc hw hu hx he t)

theorem Compose.offset_cut_iff (loc : F.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1)
    (M : PointMultiplet q.physical V τ) (label : Bool → V → Λ)
    (a one : V) (R : SU2 →* (V ≃ₗ[ℂ] V)) (v : ℂ)
    (z : Z) (B : WilsonWord (Op H)) (he : 0 < e) :
    bandRestored s he (rawN q (frameLabels M label a one R v z w) v w) n₀ B.field ↔
    ∀ t, 0 ≤ t → Tendsto (offsetPair M label (label false (a - v • one)) w v z e t)
      atTop (𝓝 (restoreBand s n₀ e (B.field t))) := by
  choose X l using raw_offset_limit (q:=q) loc hw hu (frameLabels M label a one R v z w) v he
  have k (t : ℝ) :
      Tendsto (offsetPair M label (label false (a - v • one)) w v z e t) atTop (𝓝 (X t)) :=
    (l t).congr (raw_offset_pair M label a one R v z w e t)
  rw [band_restored_iff he (X:=X) (fun t _ => l t)]
  exact ⟨fun h t ht => by rw [h t ht]; exact k t,
    fun h t ht => tendsto_nhds_unique (h t ht) (k t)⟩

omit [FiniteDimensional ℂ E₀] [FiniteDimensional ℂ E₁] in
theorem Compose.basis_cut_iff (loc : F.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1)
    (R : SU2 →* (V ≃ₗ[ℂ] V)) :
    (∀ u ∈ ({UniformGradient.north,UniformGradient.south} : Set Z),
      ∀ e, ∀ he : e ∈ Ioc (0:ℝ) 1, bandRestored s he.1
        (rawN q (frameLabels M label a one R v u w) v w) n₀ (K.ray u).field) ↔
    basisExpansion M label a one v w K n₀ := by
  constructor
  · intro h e he t ht u hu'
    exact (offset_cut_iff loc hw hu M label a one R v u (K.ray u) he.1).mp (h u hu' e he) t ht
  intro h u hu' e he
  exact (offset_cut_iff loc hw hu M label a one R v u (K.ray u) he.1).mpr
    (fun t ht => h e he t ht u hu')

#print axioms XuGap.Compose.angular_cut_iff
#print axioms XuGap.Compose.radial_cut_iff
#print axioms XuGap.Compose.offset_cut_iff
#print axioms XuGap.Compose.basis_cut_iff
end XuGap
