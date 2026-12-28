import LocalBounds.WindowLines
import LocalBounds.ScalarModes
/-! Use the finite part of the actual scalar angular word in the
reference frame. There are no assumed Casimir or projection maps. -/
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

def Compose.modeLines (M : PointMultiplet q.physical V τ)
    (A : SL2 →* (V ≃ₗ[ℂ] V)) (label : Bool → V → Λ) (a one : V) (v : ℂ)
    (rot : pointRotations M (restrictSpin A)) : Prop :=
  ∀ w : Momentum, w 0 = 0 → ‖w‖ = 1 →
  ∃ (Ω E₀ E₁ I : Type) (_ : MeasurableSpace Ω)
    (_ : NormedAddCommGroup E₀) (_ : InnerProductSpace ℂ E₀) (_ : FiniteDimensional ℂ E₀)
    (_ : NormedAddCommGroup E₁) (_ : InnerProductSpace ℂ E₁) (_ : FiniteDimensional ℂ E₁)
    (D₀ : AngularExpansion Ω E₀ E₁) (P : Separated I V)
    (w₀ : Ω) (N : AngularWord P (E₁ × Z)) (fp : FinitePart)
    (Φ : AngularWord P Unit) (n : ℕ) (d₀ : Fin n → ℝ → ℂ) (X : Fin n → firstForm V)
    (Y : Z → Fin 2 → I → ℝ → ℂ) (err : meanRemainder P d₀ X Y),
    scalarModes A (M.bar 1) (Φ.part fp () - v^2 • one) ∧
    (∀ j, firstTensor A (X j)) ∧ angularBasis N ∧
    (∀ u ∈ ({UniformGradient.north, UniformGradient.south} : Set Z),
      unitRadial s (rawN q (frameLabels M label a one (restrictSpin A) v u w) v w)) ∧
    ∀ z : Z, ∀ hz : orthogonalFrame z w, windowRay M A label a one v rot D₀ w₀ N Φ err hz.1 w

theorem Compose.mode_windows_iff (poly : tensorOrbits A) {rot : pointRotations M (restrictSpin A)} :
    modeLines M A label a one v rot ↔ windowLines M A label a one v rot := by
  constructor
  · intro lines w hw hu
    obtain ⟨Ω,E₀,E₁,I,_,_,_,_,_,_,_,D₀,P,w₀,N,fp,Φ,n,d₀,X,Y,err,root,law,
      lin,basis,all⟩ := lines w hw hu
    obtain ⟨S,v₀,ref,eq,fixed⟩ := (scalar_modes_iff (M:=M) poly).mp root
    refine ⟨Ω,E₀,E₁,I,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,D₀,S,P,w₀,v₀,N,fp,Φ,n,d₀,X,Y,err,ref,law,?_,?_,lin,basis,all⟩
    · intro j
      rw [eq,map_sub,map_smul,smul_eq_mul,Φ.test_part]
    rw [eq,fixed]
  intro lines w hw hu
  obtain ⟨Ω,E₀,E₁,I,_,_,_,_,_,_,_,D₀,S,P,w₀,v₀,N,fp,Φ,n,d₀,X,Y,err,ref,law,scalar,target,
    lin,basis,all⟩ := lines w hw hu
  refine ⟨Ω,E₀,E₁,I,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,D₀,P,w₀,N,fp,Φ,n,d₀,X,Y,err,?_,law,lin,basis,all⟩
  rw [measured_scalar scalar]
  exact reference_modes ref target

#print axioms XuGap.Compose.mode_windows_iff
end XuGap
