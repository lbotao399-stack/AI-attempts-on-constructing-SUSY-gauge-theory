import LocalBounds.LaboratoryBounds
import LocalBounds.FrameRequests
/-! Choose the linear gradient once for each spatial separation.
Only the two observable outputs may depend on the spinor as well.
The two independently chosen finite covers can then reuse exactly
the same values whenever they query an overlapping pair. -/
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


def Compose.laboratoryLines (M : PointMultiplet q.physical V τ)
    (A : SL2 →* (V ≃ₗ[ℂ] V)) (label : Bool → V → Λ) (a one : V) (v : ℂ)
    (read : ℝ → V →ₗ[ℂ] Op H) : Prop :=
  ∀ w : Momentum, w 0 = 0 → ‖w‖ = 1 →
  ∃ (Ω E₀ E₁ I : Type) (_ : MeasurableSpace Ω)
    (_ : NormedAddCommGroup E₀) (_ : InnerProductSpace ℂ E₀) (_ : FiniteDimensional ℂ E₀)
    (_ : NormedAddCommGroup E₁) (_ : InnerProductSpace ℂ E₁) (_ : FiniteDimensional ℂ E₁)
    (D₀ : AngularExpansion Ω E₀ E₁) (S : DottedSpin V Z) (P : Separated I V)
    (K : UnitGradient D₀ S P (Op H)) (fp : FinitePart) (n₀ : ℕ),
    dottedCoefficients A S K.v ∧ basisExpansion M label a one v w K n₀ ∧
    ∀ z : Z, orthogonalFrame z w → ∀ rel : testRelations hookTests F q
      (frameLabels M label a one (restrictSpin A) v z w) z w,
      ∃ X Y : ℝ → Op H, laboratoryExpansion M A one v read K fp z w (testSite rel v) X Y

def Compose.compatibleExpansion (M : PointMultiplet q.physical V τ)
    (A : SL2 →* (V ≃ₗ[ℂ] V)) (label : Bool → V → Λ) (a one : V) (v : ℂ)
    (read : ℝ → V →ₗ[ℂ] Op H) (z : Z) (w : Momentum)
    (x : ℕ → ℝ → physicalSite q z w) (γ : ℝ → Z →ₗ[ℂ] Op H) (X Y : ℝ → Op H) : Prop :=
  ∃ (Ω E₀ E₁ I : Type) (_ : MeasurableSpace Ω)
    (_ : NormedAddCommGroup E₀) (_ : InnerProductSpace ℂ E₀) (_ : FiniteDimensional ℂ E₀)
    (_ : NormedAddCommGroup E₁) (_ : InnerProductSpace ℂ E₁) (_ : FiniteDimensional ℂ E₁)
    (D₀ : AngularExpansion Ω E₀ E₁) (S : DottedSpin V Z) (P : Separated I V)
    (K : UnitGradient D₀ S P (Op H)) (fp : FinitePart) (n₀ : ℕ),
    dottedCoefficients A S K.v ∧ basisExpansion M label a one v w K n₀ ∧
    (∀ e, 0 < e → γ e = bandGradient K fp (read e) (restoreBand s n₀ e)) ∧
    laboratoryExpansion M A one v read K fp z w x X Y

theorem Compose.choose_laboratory (lines : laboratoryLines M A label a one v read) :
    ∃ (Γ : Momentum → ℝ → Z →ₗ[ℂ] Op H) (X Y : Z → Momentum → ℝ → Op H),
      ∀ z w, orthogonalFrame z w → ∀ rel : testRelations hookTests F q
      (frameLabels M label a one (restrictSpin A) v z w) z w,
        compatibleExpansion M A label a one v read z w (testSite rel v) (Γ w) (X z w) (Y z w) := by
  classical
  have first : ∀ w : Momentum, w 0 = 0 → ‖w‖ = 1 →
      ∃ γ : ℝ → Z →ₗ[ℂ] Op H, ∀ z, orthogonalFrame z w →
        ∀ rel : testRelations hookTests F q
      (frameLabels M label a one (restrictSpin A) v z w) z w,
          ∃ X Y : ℝ → Op H, compatibleExpansion M A label a one v read z w (testSite rel v) γ X Y := by
    intro w hw hu
    obtain ⟨Ω,E₀,E₁,I,_,_,_,_,_,_,_,D₀,S,P,K,fp,n₀,parts,basis,all⟩ := lines w hw hu
    refine ⟨fun e => bandGradient K fp (read e) (restoreBand s n₀ e),?_⟩
    intro z hz rel
    obtain ⟨X,Y,he⟩ := all z hz rel
    exact ⟨X,Y,Ω,E₀,E₁,I,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,inferInstance,D₀,S,P,K,fp,n₀,parts,basis,fun _ _ => rfl,he⟩
  choose! Γ k using first
  have second : ∀ z w, orthogonalFrame z w → ∀ rel : testRelations hookTests F q
      (frameLabels M label a one (restrictSpin A) v z w) z w,
      ∃ X Y : ℝ → Op H, compatibleExpansion M A label a one v read z w (testSite rel v) (Γ w) X Y :=
    fun z w h => k w h.2.2.1 h.2.2.2 z h
  choose! X Y k₂ using second
  exact ⟨Γ,X,Y,k₂⟩

#print axioms XuGap.Compose.choose_laboratory
end XuGap
