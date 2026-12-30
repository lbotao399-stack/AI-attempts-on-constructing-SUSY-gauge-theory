import SelectedSector.Regulated
import SelectedSector.Measurements
import SelectedSector.Annulus

/-! Apply the original E4 terminal to the actually measured
reference shell. All angular, parity and orbital actions use the
same reconstructed coefficient table. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 3200000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
variable {N : Laws J Z.fields} {O : Orbit J M B}
variable {E V Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
variable {I : Labels b q bar}
variable {T : Type} {p : Separated T (N.Space Z)} {L₀ : SiteData T (N.Space Z)}
    {tb : TensorBasis (N.Space Z)} {d m k : ℕ}
    {W₀ : TensorWindow tb m} {out : Fin k → N.Space Z}
attribute [local instance] sphere_compact angularHilbert_finite
variable [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [SecondCountableTopology L]
variable {E₂ W₂ I₂ : Type} [AddCommGroup E₂] [Module ℂ E₂] [AddCommGroup W₂]
    [Module ℂ W₂] {shell : RotationTests E₂}
    {coupling : E₂ →ₗ[ℂ] N.Space Z →ₗ[ℂ] W₂}

omit [FiniteDimensional ℂ V] in
theorem PhysicalTests.from_surface (h : PhysicalTests N O I neutral d W₀ p out L₀)
    (a : ScalarShell b q neutral) (w : SeparatedTests (O.parity N) p L₀)
    (empty : Empty N O p L₀)
    (ref : NativeMeasuredReferencePacket (I:=I₂) (O.parity N) tb shell coupling)
    (energy : ∀ b₀ : Interpolation (response p out (compactSpace d W₀ (O.lorentz N) p out)),
      SurfaceRemainders (O.special N) (cartesianModes d)
        (reconstructed b₀ ref.law ref.point_act (O.sign N) L₀) (N.phi Z))
    (c : FinitePart) (cal : J.calibrated Z.fields) (ca : CapLift Z.action)
    (hn : point Z.fields (false,s) ^ 2 ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ S.HP d = 0 ∧
      LinearMap.range (S.cut d).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum:H)} : Set H) ∧
      ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2-‖p.2‖^2 := by
  obtain ⟨b₀⟩ := interpolation_exists (response p out (compactSpace d W₀ (O.lorentz N) p out))
  have act := reconstructed_action b₀ ref.law ref.point_act (O.sign N) L₀
  have ord := h.angular.ordered b₀ ref.law ref.point_act (O.sign N) (O.special N)
    (N.phi Z) h.contains
  have su := energy b₀
  let X := h.exclusion.wilson hn a w empty ord act c
  have all := measured_lines (O.special N) (O.multiplet N).current_even ord ref
    w.ward act (w.translation euclideanFlows uniformAngle) ca X su (O.finite N) (O.sign N)
    (O.X N) (O.Xstar N)
  have hv : (N.chart Z).mean (N.phi Z) ≠ 0 :=
    fun hz => X.nonzero (by rw [hz]; norm_num)
  refine NativeE4SourcePacket.terminal_of_lines (Ω:=UnitSphere₃) (E₀:=AngularHilbert d)
    (E₁:=AngularHilbert d) (I:=T) (O.multiplet N) (O.parity N) (N.packet Z)
    (N.normalized Z cal) ca hv (O.finite N) (O.even N) (O.odd N)
    (N.identity Z) (N.mass Z) (N.pointScalar Z) (O.invariant N) rfl ?_
  intro v hv h₀
  obtain ⟨K,n,Y,col,ray⟩ := all v hv h₀
  exact ⟨(cartesianModes d).expansion,ref.dotted.spin ref.law.weights,p,K,c,n,Y,col,ray⟩

omit [FiniteDimensional ℂ V] in
theorem PhysicalTests.terminal (h : PhysicalTests N O I neutral d W₀ p out L₀)
    (a : ScalarShell b q neutral) (w : SeparatedTests (O.parity N) p L₀)
    (empty : Empty N O p L₀)
    (ref : NativeMeasuredReferencePacket (I:=I₂) (O.parity N) tb shell coupling)
    (reg : Regulated (O.special N) (N.phi Z) p L₀ W₀)
    (c : FinitePart) (cal : J.calibrated Z.fields) (ca : CapLift Z.action)
    (hn : point Z.fields (false,s) ^ 2 ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ S.HP d = 0 ∧
      LinearMap.range (S.cut d).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum:H)} : Set H) ∧
      ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2-‖p.2‖^2 := by
  exact h.from_surface a w empty ref
    (fun b₀ => reg.convert b₀ ref.law ref.point_act (O.sign N) h.angular) c cal ca hn

#print axioms XuGap.SelectedSector.PhysicalTests.from_surface
#print axioms XuGap.SelectedSector.PhysicalTests.terminal
end XuGap.SelectedSector
