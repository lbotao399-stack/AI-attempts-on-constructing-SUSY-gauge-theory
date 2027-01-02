import SelectedSector.Measured
import SelectedSector.Anomaly
import SelectedSector.Wilson
import SelectedSector.Terminal

/-! Input on the actual faithful field space before selecting a
finite part, radial primitive, oriented Wilson line or mass threshold. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2500000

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
attribute [local instance] sphere_compact
variable {τ : ℕ → ℝ}

structure Measurements (N : Laws J Z.fields) (O : Orbit J M B) (P : Periodic A ξ ξP)
    (I : Labels b q bar) (τ : ℕ → ℝ) where
  α : Type
  [directions : Fintype α]
  ρ : SphereLaw
  flow : SphereFlows α
  E' : Type
  [norm : NormedAddCommGroup E']
  [inner : InnerProductSpace ℂ E']
  [finite : FiniteDimensional ℂ E']
  modes : AngleModes ρ flow E'
  T : Type
  p : Separated T (N.Space Z)
  tests : T → ℝ → SpherePair (N.Space Z)
  table : WilsonTable E' (N.Space Z)
  d : OrderedOPE (O.special N) modes table p tests (N.phi Z)
  probe : ProbeWard (O.parity N) p tests
  translation : AngularTranslation ρ flow (N.fields Z) tests
  basis : TensorBasis (N.Space Z)
  E₂ : Type
  W₂ : Type
  I₂ : Type
  [plus : AddCommGroup E₂]
  [module : Module ℂ E₂]
  [add : AddCommGroup W₂]
  [scalar : Module ℂ W₂]
  shell : RotationTests E₂
  coupling : E₂ →ₗ[ℂ] N.Space Z →ₗ[ℂ] W₂
  reference : NativeMeasuredReferencePacket (I:=I₂) (O.parity N) basis shell coupling
  lift : OrbitalLift modes B
  covariance : WilsonAction (O.parity N) reference.point lift table
  surface : SurfaceRemainders (O.special N) modes table (N.phi Z)
  registered : NeutralAction M I neutral
  agrees : Matching N P I τ d.average.word

attribute [local instance] Measurements.directions Measurements.norm Measurements.inner
  Measurements.finite Measurements.plus Measurements.module Measurements.add Measurements.scalar

variable [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [SecondCountableTopology L]

open NativeSchwartz

theorem Measurements.terminal (D : Measurements N O P I τ)
    (R : Extraction) (hτ : Tendsto τ atTop atTop) (cal : J.calibrated Z.fields)
    (c : CapLift Z.action) (e : point Z.fields (false,s) ^ 2 = ξ) (hn : ξ ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ S.HP d = 0 ∧
      LinearMap.range (S.cut d).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum:H)} : Set H) ∧
      ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2-‖p.2‖^2 := by
  let X := D.agrees.wilson D.d R hτ D.registered e hn
  have a := measured_lines (O.special N) (O.multiplet N).current_even D.d D.reference
    D.probe D.covariance D.translation c X D.surface (O.finite N) (O.sign N)
    (O.X N) (O.Xstar N)
  have hv : (N.chart Z).mean (N.phi Z) ≠ 0 :=
    fun hz => X.nonzero (by rw [hz]; norm_num)
  refine NativeE4SourcePacket.terminal_of_lines (Ω:=UnitSphere₃) (E₀:=D.E') (E₁:=D.E')
    (I:=D.T) (O.multiplet N) (O.parity N) (N.packet Z) (N.normalized Z cal) c hv
    (O.finite N) (O.even N) (O.odd N) (N.identity Z) (N.mass Z) (N.pointScalar Z)
    (O.invariant N) rfl ?_
  intro w hw he
  obtain ⟨K,n,Y,col,ray⟩ := a w hw he
  exact ⟨D.modes.expansion,D.reference.dotted.spin D.reference.law.weights,D.p,K,R.part τ hτ,
    n,Y,col,ray⟩

#print axioms XuGap.SelectedSector.Measurements
#print axioms XuGap.SelectedSector.Measurements.terminal
end XuGap.SelectedSector
