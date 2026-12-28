import LocalBounds.RayForms
import LocalBounds.LaboratoryLines
/-! A version at the level of unprojected, time-regularised
products on the common domain. There are no chosen readings,
test-relation witnesses or projected products in these hypotheses. -/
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


def Compose.matrixRay (M : PointMultiplet q.physical V τ) (A : SL2 →* (V ≃ₗ[ℂ] V))
    (label : Bool → V → Λ) (a one : V) (v : ℂ)
    (K : UnitGradient D₀ S P (Op H)) (fp : FinitePart) (z : Z) (w : Momentum) : Prop :=
  let ℓ := frameLabels M label a one (restrictSpin A) v z w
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
    commonTail F label (rawU q ℓ v w)
      (localExpansion C.U G.U (rayColumn z) (D₀.ev K.w)) ∧
    radialForms s (rawM q ℓ v w) m₀ B₀

def Compose.matrixLines (M : PointMultiplet q.physical V τ)
    (A : SL2 →* (V ≃ₗ[ℂ] V)) (label : Bool → V → Λ) (a one : V) (v : ℂ) : Prop :=
  ∀ w : Momentum, w 0 = 0 → ‖w‖ = 1 →
  ∃ (Ω E₀ E₁ I : Type) (_ : MeasurableSpace Ω)
    (_ : NormedAddCommGroup E₀) (_ : InnerProductSpace ℂ E₀) (_ : FiniteDimensional ℂ E₀)
    (_ : NormedAddCommGroup E₁) (_ : InnerProductSpace ℂ E₁) (_ : FiniteDimensional ℂ E₁)
    (D₀ : AngularExpansion Ω E₀ E₁) (S : DottedSpin V Z) (P : Separated I V)
    (K : UnitGradient D₀ S P (Op H)) (fp : FinitePart) (n₀ : ℕ),
    dottedCoefficients A S K.v ∧
    (∀ u ∈ ({UniformGradient.north, UniformGradient.south} : Set Z),
      radialForms s (rawN q (frameLabels M label a one (restrictSpin A) v u w) v w) n₀ (K.ray u)) ∧
    ∀ z : Z, orthogonalFrame z w → matrixRay M A label a one v K fp z w

theorem Compose.matrix_laboratory (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (lines : matrixLines M A label a one v) :
    laboratoryLines M A label a one v (readFromTests (samples_physical loc h)) := by
  intro w hw hu
  obtain ⟨Ω,E₀,E₁,I,_,_,_,_,_,_,_,D₀,S,P,K,fp,n₀,parts,basis,all⟩ := lines w hw hu
  refine ⟨Ω,E₀,E₁,I,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,D₀,S,P,K,fp,n₀,parts,
    raw_basis loc hw hu (R:=restrictSpin A) basis,?_⟩
  intro z hz rel
  obtain ⟨U,W,J,_,_,_,_,R₀,β,A',φ,shell,d,C,G,B₀,m₀,r₁,r₂,slots,axes,act,st,small,raw⟩ :=
    all z hz
  let read := readFromTests (samples_physical loc h)
  refine ⟨(fun e => read e (C.primitive + G.primitive fp K.w) +
      restoreBand s m₀ e (B₀.integrated fp)),(fun e => read e (d.higher K.v)),
    U,W,J,inferInstance,inferInstance,inferInstance,inferInstance,R₀,β,A',φ,shell,d,C,G,B₀,m₀,
    r₁,r₂,slots,axes,act,st,?_,?_,rfl,rfl⟩
  · exact fun _ he => raw_angular loc h hw hu (test_components rel v) small he.1
  · exact fun _ he => raw_radial loc hw hu (test_components rel v) raw he

#print axioms XuGap.Compose.matrix_laboratory
end XuGap
