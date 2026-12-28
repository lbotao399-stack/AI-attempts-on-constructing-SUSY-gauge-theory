import LocalBounds.UnitWilson
import LocalBounds.BasisGradient
/-! Two independent raw N columns at energy one give all basis
limits of a common gradient. Both exponents are absorbed before
the linear extension, while the point reading is kept fixed. -/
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
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {D₀ : AngularExpansion Ω E₀ E₁} {P : Separated I V} {S : DottedSpin V Z}
    {K : UnitGradient D₀ S P (Op H)} {fp : FinitePart}
    {R₀ : RotationFields V} {β : PointBoost R₀.q}
    {A' : RotationTests U} {φ : U →ₗ[ℂ] V →ₗ[ℂ] W}
    {shell : RotationShell R₀ A' φ J} {d : DottedFrame S z R₀.q}


theorem Compose.two_radial (loc : F.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1)
    (D₀ : AngularExpansion Ω E₀ E₁) (S : DottedSpin V Z)
    (w₀ : Ω) (v₀ : V) (i : V →ₗ[ℂ] Op H) {N : AngularWord P (E₁ × Z)}
    (hN : angularBasis N) (R : SU2 →* (V ≃ₗ[ℂ] V))
    (raw : ∀ u ∈ ({UniformGradient.north, UniformGradient.south} : Set Z),
      unitRadial s (rawN q (frameLabels M label a one R v u w) v w)) :
    ∃ X Y : WilsonWord (Op H), basisExpansion M label a one v w
      (gradientFromPair D₀ S w₀ v₀ i hN X Y) 0 := by
  obtain ⟨X,hX⟩ := column_restrict.mp (raw _ (Set.mem_insert _ _))
  obtain ⟨Y,hY⟩ := column_restrict.mp
    (raw _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  refine ⟨X,Y,(basis_cut_iff loc hw hu R).mp ?_⟩
  intro u h e he
  change bandRestored s he.1 _ 0 (wilsonPair X Y u).field
  rcases h with rfl | h
  · rw [funext (wilson_pair_north X Y)]
    exact hX e he
  rw [Set.mem_singleton_iff] at h
  subst u
  rw [funext (wilson_pair_south X Y)]
  exact hY e he

#print axioms XuGap.Compose.two_radial
end XuGap
