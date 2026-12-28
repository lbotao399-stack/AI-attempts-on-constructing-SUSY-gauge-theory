import LocalBounds.RawWindows
import LocalBounds.MarkedLines
/-! Only rate estimates on the two original products. The common
finite part, the fields and the angular measurements are unchanged. -/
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

attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul
attribute [local instance] mean_finite

def Compose.radialRay (M : PointMultiplet q.physical V τ) (A : SL2 →* (V ≃ₗ[ℂ] V))
    (label : Bool → V → Λ) (a one : V) (v : ℂ)
    (rot : pointRotations M (restrictSpin A)) (poly : tensorOrbits A)
    (P : Separated I V)
    (T₀ T₁ : I → ℝ → ℂ) (Z₀ : I → ℝ → ℂ) (Y₀ : I → ℝ → firstForm ℂ)
    (hz : direction z 0 = 1) (w : Momentum) : Prop :=
  let ℓ := frameLabels M label a one (restrictSpin A) v z w
  let R₀ := rotatedFields rot (axis_companion hz)
  ∃ (readings : shellReadings euAnnulus V I) (κ : ℂ)
    (Q : I → I) (L₀ : Fin 2 → I → I)
    (J : I → I) (H₀ : I → ℝ → ℂ),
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
    radialTests s univ (rawM q ℓ v w)

def Compose.radialLines (M : PointMultiplet q.physical V τ)
    (A : SL2 →* (V ≃ₗ[ℂ] V)) (label : Bool → V → Λ) (a one : V) (v : ℂ)
    (rot : pointRotations M (restrictSpin A)) (poly : tensorOrbits A) : Prop :=
  ∀ w : Momentum, w 0 = 0 → ‖w‖ = 1 →
  ∃ (I : Type) (P : Separated I V) (fp : FinitePart) (T₀ T₁ : I → ℝ → ℂ)
    (Z₀ : I → ℝ → ℂ) (Y₀ : I → ℝ → firstForm ℂ),
    localFit P T₀ ∧ localFit P T₁ ∧ localFit P Z₀ ∧
    scalarCompact P Z₀ one v poly ∧
    (∃ ψ, ∀ j, fp.value (Z₀ j) - v^2 * P.eval j one = P.eval j (M.bar 1 ψ)) ∧
    basisFit P (meanInput Y₀) ∧ firstCompact P Y₀ poly ∧
    (∀ u ∈ ({UniformGradient.north, UniformGradient.south} : Set Z),
      radialTests s {0} (rawN q (frameLabels M label a one (restrictSpin A) v u w) v w)) ∧
    ∀ z : Z, ∀ hz : orthogonalFrame z w, radialRay M A label a one v rot poly P T₀ T₁ Z₀ Y₀ hz.1 w

theorem Compose.radial_marked_ray (loc : F.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) {poly : tensorOrbits A}
    {rot : pointRotations M (restrictSpin A)} {hz : direction z 0 = 1}
    {T₀ T₁ Z₀ : I → ℝ → ℂ} {Y₀ : I → ℝ → firstForm ℂ} :
    radialRay M A label a one v rot poly P T₀ T₁ Z₀ Y₀ hz w ↔
      markedRay M A label a one v rot poly P T₀ T₁ Z₀ Y₀ hz w := by
  let ℓ := frameLabels M label a one (restrictSpin A) v z w
  have eq := (radial_equivalence (q:=q) loc hw hu ℓ v).1
  constructor
  · rintro ⟨r,κ,Q,L₀,J,H₀,p,qw,se,nz,st,du,dv,cm,f,ax,an,band,e⟩
    obtain ⟨d,B,rest⟩ := eq.mp e
    exact ⟨r,κ,Q,L₀,J,H₀,B,d,p,qw,se,nz,st,du,dv,cm,f,ax,an,band,rest⟩
  rintro ⟨r,κ,Q,L₀,J,H₀,B,d,p,qw,se,nz,st,du,dv,cm,f,ax,an,band,e⟩
  exact ⟨r,κ,Q,L₀,J,H₀,p,qw,se,nz,st,du,dv,cm,f,ax,an,band,eq.mpr ⟨d,B,e⟩⟩

theorem Compose.radial_marked (loc : F.Local g q.positive hookTests)
    {poly : tensorOrbits A} {rot : pointRotations M (restrictSpin A)} :
    radialLines M A label a one v rot poly ↔ markedLines M A label a one v rot poly := by
  constructor
  · intro h w hw hu
    obtain ⟨I,P,fp,T₀,T₁,Z₀,Y₀,fit,fit',scalar,inv,tested,mean,trans,basis,all⟩ := h w hw hu
    refine ⟨I,P,fp,T₀,T₁,Z₀,Y₀,fit,fit',scalar,inv,tested,mean,trans,?_,?_⟩
    · exact fun u hu' => (radial_equivalence (q:=q) loc hw hu _ v).2.mp (basis u hu')
    exact fun z hz => (radial_marked_ray (q:=q) loc hw hu).mp (all z hz)
  intro h w hw hu
  obtain ⟨I,P,fp,T₀,T₁,Z₀,Y₀,fit,fit',scalar,inv,tested,mean,trans,basis,all⟩ := h w hw hu
  refine ⟨I,P,fp,T₀,T₁,Z₀,Y₀,fit,fit',scalar,inv,tested,mean,trans,?_,?_⟩
  · exact fun u hu' => (radial_equivalence (q:=q) loc hw hu _ v).2.mpr (basis u hu')
  exact fun z hz => (radial_marked_ray (q:=q) loc hw hu).mpr (all z hz)

#print axioms XuGap.Compose.radial_marked_ray
#print axioms XuGap.Compose.radial_marked
end XuGap
