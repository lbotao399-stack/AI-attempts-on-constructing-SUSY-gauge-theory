import LocalBounds.LaboratoryExpansion
import LocalBounds.SitePowers
import LocalBounds.C5Read
import LocalBounds.SiteWeights
/-! Transfer and timelike estimates for the same two physical
functions as in the initial displacement. The M restoration cost
is obtained on every positive energy band. -/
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

attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {X Y : ℝ → H →L[ℂ] H}

theorem Compose.laboratory_bounds (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (cov : slotCovariant T M encode A) (stat : slotStatistics M encode A)
    (turn : ∀ k : SU2, turnsFamily F (T k.val)) (var : rawVariations F q) (law : dottedLaw q T)
    (hv : v ≠ 0) (p : Probe L) {x : ℕ → ℝ → physicalSite q p.spinor p.w}
    (hx : siteComponents F ℓ v x)
    (hb : F.parity (ℓ 3) = false) (hs : F.parity (ℓ 0) = false)
    (ha : F.parity (ℓ 1) = true) (he : F.parity (ℓ 2) = true)
    (wt : siteWeights T F p ℓ) (pw : sitePowers F ℓ)
    (parts : dottedCoefficients A S K.v)
    (expan : laboratoryExpansion M A one v (readFromTests (samples_physical loc h))
      K fp p.spinor p.w x X Y) :
    transferBounds hv p x X Y ∧
      timelikeSites (physicalProj m Spectral.timelike) hv p x x X Y := by
  obtain ⟨U,W,J,_,_,_,_,R₀,β,A',φ,shell,d,C,G,B₀,m₀,_,_,_,axes,act,st,_,raw,rfl,rfl⟩ := expan
  obtain ⟨_,pure,eigen⟩ := two_primitives C G axes stat st
  have ht := slot_expansion reg loc h T unit mul strong motion cov (probe_axis p) eigen pure
  have ps := hb.trans hs.symm
  have pa := he.trans ha.symm
  obtain ⟨u,hu⟩ := split_local q T unit mul strong motion loc p hx hb ps pa wt
    (restoreBand s m₀) (restore_growth s m₀) fp B₀ _ ht raw
  obtain ⟨Z₀,c,hc,hz,hw,eq⟩ := local_limits_word g q.positive T hu
  have ev : (fun e => readFromTests (samples_physical loc h) e
      (C.primitive + G.primitive fp K.w) + restoreBand s m₀ e (B₀.integrated fp)) =ᶠ[𝓝[>] (0:ℝ)]
      wordValue s Z₀ := Eventually.mono self_mem_nhdsWithin fun e he' => eq e he'
  have high := slot_high reg loc h T unit mul strong motion cov stat d K.v act parts
  have six := six_from_singles q T unit mul strong motion loc var law hv p hx pw hb hs ha he wt
  refine ⟨six_and_sources hv six
    (even_operator_bound q T unit mul strong motion loc var law hv p hc hz hw ev)
    (high_operator_bound g q.positive T unit mul strong motion loc high hv p),?_⟩
  exact timelike_from_fields q T unit mul strong motion loc turn var law hv p ℓ hx ps pa
    (site_weights q T unit mul strong motion loc p ℓ hx wt) hc hz hw ev high

#print axioms XuGap.Compose.laboratory_bounds
end XuGap
