import SelectedSector.CommonLab
import SelectedSector.EmptyEntry
import SelectedSector.SurfaceAt

/-! Apply the physical terminal using a single common experiment
and the directly transferred signed surface. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 4900000

open NativeOriginalFreeSpectator947
variable {W I : Type} [AddCommGroup W] [Module ℂ W]
    {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {P : Module.End ℂ W} {T : SiteData I W}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {L : Type} [Group L] [TopologicalSpace L]
    {Z : ContinuumSector S L (Bool × W)} (N : Laws J Z.fields)
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
    (O : Orbit J M B)
variable (u : CommonSite J P T) (hp : M.a M.z = P)
attribute [local instance] sphere_compact angularHilbert_finite
variable {E V Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E} {I₀ : Labels b q bar}
    {d m k : ℕ} {tb : TensorBasis W} (w : TensorWindow tb m) (out : Fin k → W)
    {U : Submodule ℂ (NativeCanonicalCoordinates d m k)}
variable {a : L →* Module.End ℂ W} {z : L} {matrix : L →* Module.End ℂ WeylPair}
    {X : L → CartMatrix} {Y₀ : SpinSlots 1 5 →ₗ[ℂ] W} {X₀ : Sites}
variable {α : Type} {ρ : SphereLaw} {G : SphereFlows α}
    {E₀ : Type} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    {A : AngleModes ρ G E₀} {R : SlotTable E₀ W m}
variable [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [SecondCountableTopology L]
variable (h : CommonLab J a z matrix X Y₀ I₀ neutral X₀ A R)
open NativeSchwartz NativeOriginalB7PhysicalAnnulus947 NativeOriginalB7ShellQuotient947
open scoped Classical SchwartzMap FourierTransform
set_option synthInstance.maxHeartbeats 250000
local instance jointSiteShapeAdd : AddCommGroup AnnularShape :=
  Submodule.addCommGroup (R:=ℂ) (M:=SmoothFour) fixedAnnulus
local instance jointSiteShapeMod : Module ℂ AnnularShape :=
  Submodule.module (R:=ℂ) (M:=SmoothFour) fixedAnnulus
local instance jointSiteFamilyAdd : AddCommGroup (PhysicalShapeFamily X₀.r) :=
  Submodule.addCommGroup (R:=ℂ) (M:=ℕ → AnnularShape) (PhysicalShapeFamily X₀.r)
local instance jointSiteFamilyMod : Module ℂ (PhysicalShapeFamily X₀.r) :=
  Submodule.module (R:=ℂ) (M:=ℕ → AnnularShape) (PhysicalShapeFamily X₀.r)


omit [FiniteDimensional ℂ V] in
theorem CommonLab.terminal (ha : M.a = a) (hz : M.z = z) (hb : B.matrix = matrix)
    (hx : Z.action.positionEntry = X) (hy : O.R = Y₀)
    (energy : SurfaceAt (Z:=Z) N O A R h.slots.read)
    {ξ : ℂ} (empty : h.ward.empty ξ) (sq : point Z.fields (false,s)^2 = ξ)
    (hn : ξ ≠ 0) (sh : ScalarShell b q neutral) (D : Extraction)
    (cal : J.calibrated Z.fields) (c : CapLift Z.action) :
    ∃ d : ℝ, 0 < d ∧ S.HP d = 0 ∧
      LinearMap.range (S.cut d).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum:H)} : Set H) ∧
      ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2-‖p.2‖^2 := by
  subst a z matrix X Y₀
  let ext := h.ward.exterior N O rfl
  let obs := ext.separated (N.identity Z)
  have empty₀ := h.ward.vacant N O rfl empty sq X₀.v X₀.unit
  have shell := h.ward.annulus N O rfl (X:=X₀) h.spin h.orders h.moment
  let ref := shell.packet obs D
  have tests := h.tests N O rfl rfl rfl rfl rfl
  have turn := h.equator.transport (N.equiv Z) h.slots h.site (h.ward.eval N O rfl)
  have en := energy _ (pullWindow.read (N.equiv Z) h.slots)
  refine tests.from_surface sh obs empty₀.empty ref ?_ (shell.part D) cal c (sq.symm ▸ hn)
  intro b₀
  exact (tests.angular.changes b₀ ref.law ref.point_act (O.sign N) turn).surface en
    (reconstructed_integrable b₀ ref.law ref.point_act (O.sign N) _)

#print axioms XuGap.SelectedSector.CommonLab.terminal
end XuGap.SelectedSector
