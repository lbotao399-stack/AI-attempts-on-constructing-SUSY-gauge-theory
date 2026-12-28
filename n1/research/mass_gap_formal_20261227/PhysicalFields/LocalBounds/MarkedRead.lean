import LocalBounds.ObservedLines
import LocalBounds.LiftedAngle
import LocalBounds.MarkedFit
/-! Project the original angular family, taking the same canonical
lift for each null direction. Retain the actual two spinor columns,
the measured mean and the physical unit-band error. -/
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
variable {n : ℕ} {d₀ : Fin n → ℝ → ℂ} {X : Fin n → firstForm V}

variable {Ω E₀ E₁ I W U J : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [FiniteDimensional ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {D₀ : AngularExpansion Ω E₀ E₁} {P : Separated I V} {S : DottedSpin V Z}
    {K : UnitGradient D₀ S P (Op H)} {fp : FinitePart}
    {R₀ : RotationFields V} {β : PointBoost R₀.q}
    {A' : RotationTests U} {φ : U →ₗ[ℂ] V →ₗ[ℂ] W}
    {shell : RotationShell R₀ A' φ J} {d : DottedFrame S z R₀.q}

variable {Φ : AngularWord P Unit} {Y : Z → Fin 2 → I → ℝ → ℂ}

def Compose.markedRay (M : PointMultiplet q.physical V τ) (A : SL2 →* (V ≃ₗ[ℂ] V))
    (label : Bool → V → Λ) (a one : V) (v : ℂ)
    (rot : pointRotations M (restrictSpin A)) (poly : tensorOrbits A)
    (P : Separated I V)
    (T₀ T₁ : I → ℝ → ℂ) (Z₀ : I → ℝ → ℂ) (Y₀ : I → ℝ → firstForm ℂ)
    (hz : direction z 0 = 1) (w : Momentum) : Prop :=
  let ℓ := frameLabels M label a one (restrictSpin A) v z w
  let R₀ := rotatedFields rot (axis_companion hz)
  ∃ (readings : shellReadings euAnnulus V I) (κ : ℂ)
    (Q : I → I) (L₀ : Fin 2 → I → I)
    (J : I → I) (H₀ : I → ℝ → ℂ)
    (B₀ : WilsonWord (Op H)) (m₀ : ℕ),
    euParts R₀ readings ∧ pairWard R₀ (A spinCenter).toLinearMap Q readings ∧
    shellSeries P readings ∧ κ ≠ 0 ∧ stressRotation R₀ euUnitTests A P readings κ ∧
    (∀ j b, P.eval j (D1.barz M (perp z) b) = P.eval (Q j) b) ∧
    (∀ i j b, P.eval j (D1.pz M z i b) = P.eval (L₀ i j) b) ∧
    (∀ i j, meanSample Y₀ z i (Q j) =ᶠ[atTop] Z₀ (L₀ i j)) ∧
    localFit P H₀ ∧
    (∀ j x, P.eval j (R₀.along (rayColumn z) x) = P.eval (J j) x) ∧
    angleTest P H₀ poly hz ∧
    measuredBand F label P zero_lt_one (rawU q ℓ v w)
      (combinedMeasurement (meanSample Y₀ z) (displacementRead T₀ T₁ H₀ z J Q) (rayColumn z)) ∧
    integerRestored s (rawM q ℓ v w) m₀ B₀.field

theorem Compose.measured_band_congr {W₀ : ℝ → ℕ → Ops D} {he : 0 < e}
    {T₀ T₁ : I → ℝ → ℂ} (b : measuredBand F label P he W₀ T₀)
    (eq : ∀ j, T₀ j =ᶠ[atTop] T₁ j) : measuredBand F label P he W₀ T₁ := by
  obtain ⟨X,im,fit,r⟩ := b
  exact ⟨X,im,fun j => (fit j).congr' ((eq j).mono fun t h => congrArg
    (fun x => x - P.eval j (X t)) h),r⟩

theorem Compose.observed_marked {poly : tensorOrbits A}
    {rot : pointRotations M (restrictSpin A)} {w₀ : Ω}
    {T₀ T₁ : modeTests I E₁} {Z₀ : I → ℝ → ℂ} {Y₀ : I → ℝ → firstForm ℂ}
    {hz : direction z 0 = 1}
    (ray : observedRay M A label a one v rot poly D₀ w₀ P T₀ T₁ Z₀ Y₀ hz w) :
    markedRay M A label a one v rot poly P (modeAt T₀ (D₀.lift w₀))
      (modeAt T₁ (D₀.lift w₀)) Z₀ Y₀ hz w := by
  obtain ⟨readings,κ,Q,L₀,J,U₀,H₀,B₀,m₀,parts,ward,series,nz,stress,mq,mp,
    first,_,hf,hp,move,cov,band,radial⟩ := ray
  refine ⟨readings,κ,Q,L₀,J,modeAt H₀ (D₀.lift w₀),B₀,m₀,parts,ward,series,nz,stress,
    mq,mp,first,basis_all hf _,hp,angle_of_compact cov,measured_band_congr band ?_,radial⟩
  intro j
  have h := move (D₀.lift w₀) j
  rw [D₀.evaluation] at h
  filter_upwards [h] with t ht
  simp only [combinedMeasurement,modeAt,displacementRead,ht,spinAt]

#print axioms XuGap.Compose.measured_band_congr
#print axioms XuGap.Compose.observed_marked
end XuGap
