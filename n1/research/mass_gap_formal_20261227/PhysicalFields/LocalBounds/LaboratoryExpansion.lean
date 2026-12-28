import LocalBounds.OffsetLimit
import LocalBounds.RestoreBand
import LocalBounds.SlotHigh
import LocalBounds.RayAxes
/-! Unintegrated laboratory inputs. N is read at the two fixed
spinors. The angular comparison is only a limit on each fixed
positive band. M and N use independent polynomial restoring powers.
X and Y only name the resulting observable functions. -/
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

def Compose.basisExpansion (M : PointMultiplet q.physical V τ) (label : Bool → V → Λ)
    (a one : V) (v : ℂ) (w : Momentum) (K : UnitGradient D₀ S P (Op H)) (n₀ : ℕ) : Prop :=
  ∀ e ∈ Ioc (0:ℝ) 1, ∀ t, 0 ≤ t →
    ∀ u ∈ ({UniformGradient.north, UniformGradient.south} : Set Z),
      Tendsto (offsetPair M label (label false (a - v • one)) w v u e t)
        atTop (𝓝 (restoreBand s n₀ e ((K.ray u).field t)))

def Compose.laboratoryExpansion (M : PointMultiplet q.physical V τ) (A : SL2 →* (V ≃ₗ[ℂ] V))
    (one : V) (v : ℂ) (read : ℝ → V →ₗ[ℂ] Op H) (K : UnitGradient D₀ S P (Op H))
    (fp : FinitePart) (z : Z) (w : Momentum) (x : ℕ → ℝ → physicalSite q z w)
    (X Y : ℝ → Op H) : Prop :=
  ∃ (U W J : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
    (_ : AddCommGroup W) (_ : Module ℂ W)
    (R₀ : RotationFields V) (β : PointBoost R₀.q)
    (A' : RotationTests U) (φ : U →ₗ[ℂ] V →ₗ[ℂ] W)
    (shell : RotationShell R₀ A' φ J) (d : DottedFrame S z R₀.q)
    (C : CollisionDescent K fp d (rayColumn z) β shell)
    (G : AngularMotion D₀ K.N z (R₀.along (rayColumn z)) R₀.q)
    (B₀ : WilsonWord (Op H)) (m₀ : ℕ),
    C.ξ = v^2 ∧ C.one = one ∧ fieldSlots M R₀ z ∧ fieldAxes A z β ∧
    (∃ r, ∀ y, d.act y = A r y) ∧ angularSymmetry G β K.w ∧
    (∀ e ∈ Ioc (0:ℝ) 1, Tendsto (fun t => inwardU x e t -
      read e (localExpansion C.U G.U (rayColumn z) (D₀.ev K.w) t)) atTop (𝓝 0)) ∧
    (∀ e, 0 < e → ∀ t, 0 ≤ t → restoreBand s m₀ e (B₀.field t) = inwardM x e t) ∧
    X = (fun e => read e (C.primitive + G.primitive fp K.w) +
      restoreBand s m₀ e (B₀.integrated fp)) ∧ Y = (fun e => read e (d.higher K.v))

variable {Γ : Momentum → ℝ → Z →ₗ[ℂ] Op H} {n₀ : ℕ}
    {X Y : ℝ → H →L[ℂ] H}

theorem Compose.laboratory_start (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (stat : slotStatistics M encode A) (p : Probe L)
    {x : ℕ → ℝ → physicalSite q p.spinor p.w}
    (hx : siteComponents F (frameLabels M label a one R v p.spinor p.w) v x)
    (grad : ∀ e, 0 < e → Γ p.w e =
      bandGradient K fp (readFromTests (samples_physical loc h) e) (restoreBand s n₀ e))
    (basis : basisExpansion M label a one v p.w K n₀)
    (expan : laboratoryExpansion M A one v (readFromTests (samples_physical loc h))
      K fp p.spinor p.w x X Y) :
    startIdentity v p x Γ X Y := by
  obtain ⟨U,W,J,_,_,_,_,R₀,β,A',φ,shell,d,C,G,B₀,m₀,_,_,slots,axes,_,st,small,raw,rfl,rfl⟩ := expan
  have par := (two_primitives C G axes stat st).1
  refine split_start loc p C G B₀ _ (restoreBand s n₀) (restoreBand s m₀) hx grad ?_
  intro e he
  refine ⟨small e he,?_,?_,?_,raw e he.1⟩
  · intro b _
    rw [field_direction slots]
    exact sample_translation loc h he.1 p.spinor b
  · intro b hb
    rw [slots.1]
    exact sample_dotted loc h he.1 p.spinor b (par b hb)
  · intro t ht
    exact basis_radial loc h p.spatial p.unit hx he K (restoreBand s n₀ e) t ht (basis e he t ht)

#print axioms XuGap.Compose.laboratory_start
end XuGap
