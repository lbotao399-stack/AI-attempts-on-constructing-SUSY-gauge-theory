import LocalBounds.PrimitiveModes
import LocalBounds.ModeLines
/-! Scalar data in the reference direction: only scalar invariance
and one charge preimage of the actual finite part, with the same
physical multiplet as all of the measured words. -/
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

def Compose.relationLines (M : PointMultiplet q.physical V τ)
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
    (∀ r, A r (Φ.part fp () - v^2 • one) = Φ.part fp () - v^2 • one) ∧
    (∃ ψ, M.bar 1 ψ = Φ.part fp () - v^2 • one) ∧
    (∀ j, firstTensor A (X j)) ∧ angularBasis N ∧
    (∀ u ∈ ({UniformGradient.north, UniformGradient.south} : Set Z),
      unitRadial s (rawN q (frameLabels M label a one (restrictSpin A) v u w) v w)) ∧
    ∀ z : Z, ∀ hz : orthogonalFrame z w, windowRay M A label a one v rot D₀ w₀ N Φ err hz.1 w

theorem Compose.relation_modes_iff (poly : tensorOrbits A) (c : chargeColumns M A)
    {rot : pointRotations M (restrictSpin A)} :
    relationLines M A label a one v rot ↔ modeLines M A label a one v rot := by
  constructor
  · intro lines w hw hu
    obtain ⟨Ω,E₀,E₁,I,_,_,_,_,_,_,_,D₀,P,w₀,N,fp,Φ,n,d₀,X,Y,err,fixed,pre,law,
      lin,basis,all⟩ := lines w hw hu
    exact ⟨Ω,E₀,E₁,I,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,D₀,P,w₀,N,fp,Φ,n,d₀,X,Y,err,
      (column_modes_iff poly c).mpr ⟨fixed,pre⟩,law,lin,basis,all⟩
  intro lines w hw hu
  obtain ⟨Ω,E₀,E₁,I,_,_,_,_,_,_,_,D₀,P,w₀,N,fp,Φ,n,d₀,X,Y,err,root,law,
    lin,basis,all⟩ := lines w hw hu
  obtain ⟨fixed,pre⟩ := (column_modes_iff poly c).mp root
  exact ⟨Ω,E₀,E₁,I,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,D₀,P,w₀,N,fp,Φ,n,d₀,X,Y,err,fixed,pre,law,lin,basis,all⟩

theorem Compose.relation_windows_iff (poly : tensorOrbits A) (c : chargeColumns M A)
    {rot : pointRotations M (restrictSpin A)} :
    relationLines M A label a one v rot ↔ windowLines M A label a one v rot :=
  (relation_modes_iff poly c).trans (mode_windows_iff poly)

#print axioms XuGap.Compose.relation_modes_iff
#print axioms XuGap.Compose.relation_windows_iff
end XuGap
