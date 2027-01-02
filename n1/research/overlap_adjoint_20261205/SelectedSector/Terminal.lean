import SelectedSector.Lines
import SelectedSector.Normalize
import SelectedSector.Cap
import XuGap.OddCurlFromCircles

/-! The terminal theorem on the original fields. The nonzero point
is the actual vacuum reading at the original lowest label. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2500000

open NativeSchwartz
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
variable [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [SecondCountableTopology L]

theorem Lines.terminal (a : Lines N O P R I τ Ω E₀ E₁ T)
    (hτ : Tendsto τ atTop atTop) (h : NeutralAction M I neutral)
    (cal : J.calibrated Z.fields) (c : CapLift Z.action)
    (e : point Z.fields (false,s) ^ 2 = ξ) (hn : ξ ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ S.HP d = 0 ∧
      LinearMap.range (S.cut d).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum:H)} : Set H) ∧
      ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2-‖p.2‖^2 := by
  have hv : point Z.fields (false,s) ≠ 0 := fun hz => hn (by rw [←e,hz]; norm_num)
  refine NativeE4SourcePacket.terminal_of_lines (Ω:=Ω) (E₀:=E₀) (E₁:=E₁) (I:=T)
    (O.multiplet N) (O.parity N) (N.packet Z) (N.normalized Z cal) c hv
    (O.finite N) (O.even N) (O.odd N) (N.identity Z) (N.mass Z) (N.pointScalar Z)
    (O.invariant N) (N.original Z _ _) ?_
  intro w hw he
  obtain ⟨X,n,col,r⟩ := a w hw he
  exact ⟨X.space,X.spin,X.p,X.gradient,R.part τ hτ,n,X.collision hτ h e,
    col,X.collision_rays hτ h e r⟩

#print axioms XuGap.SelectedSector.Lines.terminal
end XuGap.SelectedSector
