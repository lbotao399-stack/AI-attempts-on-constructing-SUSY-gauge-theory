import SelectedSector.BareVacuum
import SelectedSector.TestedGap

/-! Prior to taking either finite part, all physical inputs are
specified on the original site table. The annular and angular
readings use its same free spectator span. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 3000000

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
variable {T : Type} {L₀ : SiteData T (N.Space Z)}
   {r : ℕ → ℝ} {tb : TensorBasis (N.Space Z)} {d m k : ℕ}
   {W₀ : TensorWindow tb m} {out : Fin k → N.Space Z}
attribute [local instance] sphere_compact angularHilbert_finite

variable {e : Exterior (O.parity N) L₀ (N.unit Z)}

def Vacant (e : Exterior (O.parity N) L₀ (N.unit Z)) : Prop :=
  ∃ i, (∀ j, e.move true j i = 0) ∧ atUnit L₀ (N.unit Z) i (N.unit Z) = 1 ∧
    VacuumSite Z (false,s) ((family L₀).radius (generator i))
      (fun y => L₀.obs i y (N.phi Z) (N.phi Z))

theorem Vacant.empty (h : Vacant e) : Empty N O e.tests (family L₀) := by
  obtain ⟨i,hi,u,t⟩ := h
  exact ⟨generator i,by rw [e.eval,u],e.kills i hi (N.identity Z),e.vacant i hi,t.lift⟩

structure Site (N : Laws J Z.fields) (O : Orbit J M B) (I : Labels b q bar)
    (neutral : Submodule ℂ E) (r : ℕ → ℝ) where
  T : Type
  L₀ : SiteData T (N.Space Z)
  exterior : Exterior (O.parity N) L₀ (N.unit Z)
  vacuum : Vacant exterior
  d : ℕ
  m : ℕ
  k : ℕ
  basis : TensorBasis (N.Space Z)
  slots : TensorWindow basis m
  out : Fin k → N.Space Z
  shell : Annulus N O basis exterior.tests (family L₀) r
  angular : PhysicalTests N O I neutral d slots exterior.tests out (family L₀)
  energy : Regulated (O.special N) (N.phi Z) exterior.tests (family L₀) slots

variable [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [SecondCountableTopology L]

open NativeSchwartz NativeOriginalB7PhysicalAnnulus947 NativeOriginalB7ShellQuotient947
open scoped Classical SchwartzMap FourierTransform
set_option synthInstance.maxHeartbeats 250000
local instance endSiteShapeAdd : AddCommGroup AnnularShape :=
  Submodule.addCommGroup (R:=ℂ) (M:=SmoothFour) fixedAnnulus
local instance endSiteShapeMod : Module ℂ AnnularShape :=
  Submodule.module (R:=ℂ) (M:=SmoothFour) fixedAnnulus
local instance endSiteFamilyAdd : AddCommGroup (PhysicalShapeFamily r) :=
  Submodule.addCommGroup (R:=ℂ) (M:=ℕ → AnnularShape) (PhysicalShapeFamily r)
local instance endSiteFamilyMod : Module ℂ (PhysicalShapeFamily r) :=
  Submodule.module (R:=ℂ) (M:=ℕ → AnnularShape) (PhysicalShapeFamily r)

omit [FiniteDimensional ℂ V] in
theorem Site.terminal (X : Site N O I neutral r) (a : ScalarShell b q neutral)
    (D : Extraction) (cal : J.calibrated Z.fields) (c : CapLift Z.action)
    (hn : point Z.fields (false,s) ^ 2 ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ S.HP d = 0 ∧
      LinearMap.range (S.cut d).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum:H)} : Set H) ∧
      ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2-‖p.2‖^2 := by
  let w := X.exterior.separated (N.identity Z)
  exact X.angular.terminal a w X.vacuum.empty (X.shell.packet w D)
    X.energy (X.shell.part D) cal c hn

#print axioms XuGap.SelectedSector.Vacant
#print axioms XuGap.SelectedSector.Vacant.empty
#print axioms XuGap.SelectedSector.Site
#print axioms XuGap.SelectedSector.Site.terminal
end XuGap.SelectedSector
