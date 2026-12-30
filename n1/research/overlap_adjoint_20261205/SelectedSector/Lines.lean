import SelectedSector.Ray

/-! A single finite part, a single Euclidean source and a common
angular expansion on each direction. The radial order of the two
dotted columns agrees. No root occurs in these source conditions. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
variable {N : Laws J Z.fields} {O : Orbit J M B}
variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP} {R : Extraction}
variable {I : Labels b q bar}
variable {Ω E₀ E₁ T : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [FiniteDimensional ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    {τ : ℕ → ℝ} {hτ : Tendsto τ atTop atTop}

variable (X : Radial N O P R I τ Ω E₀ E₁ T)

def Radial.rays (w : Momentum) : Prop :=
  let x := (1/2:ℝ) • spatialPart w
  ∀ u, ∀ hu : spinRay u 0 = 1, ⟪w,spinRay u⟫_ℝ = 0 →
    ∃ (E' W' I' : Type) (_ : AddCommGroup E') (_ : Module ℂ E')
      (_ : AddCommGroup W') (_ : Module ℂ W'),
      Nonempty (Ray X hu x E' W' I')

def Radial.columns (w : Momentum) (n : ℕ) : Prop :=
  let x := (1/2:ℝ) • spatialPart w
  ∀ j, WilsonAlong S n (X.ray (spinUnit j))
    ((N.chart Z).logN x (N.phi Z) ((N.fields Z).oneForm (spaceVector x) (spinUnit j)))

def Lines (N : Laws J Z.fields) (O : Orbit J M B) (P : Periodic A ξ ξP)
    (R : Extraction) (I : Labels b q bar) (τ : ℕ → ℝ)
    (Ω E₀ E₁ T : Type) [MeasurableSpace Ω]
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [FiniteDimensional ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁] : Prop :=
  ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
    ∃ (a : Radial N O P R I τ Ω E₀ E₁ T) (n : ℕ), a.columns w n ∧ a.rays w

theorem Radial.collision_rays (hτ : Tendsto τ atTop atTop) (h : NeutralAction M I neutral)
    {v : ℂ} (e : v^2 = ξ) {w : Momentum} (r : X.rays w) :
    (X.collision hτ h e).rays (O.finite N) w (N.phi Z) := by
  intro u hu j
  obtain ⟨E',W',I',_,_,_,_,⟨a⟩⟩ := r u hu j
  exact ⟨E',W',I',inferInstance,inferInstance,inferInstance,inferInstance,⟨a.lift hτ h e⟩⟩

#print axioms XuGap.SelectedSector.Radial.rays
#print axioms XuGap.SelectedSector.Radial.columns
#print axioms XuGap.SelectedSector.Lines
#print axioms XuGap.SelectedSector.Radial.collision_rays
end XuGap.SelectedSector
