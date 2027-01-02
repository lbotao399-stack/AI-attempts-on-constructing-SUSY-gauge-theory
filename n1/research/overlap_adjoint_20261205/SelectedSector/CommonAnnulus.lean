import SelectedSector.PullMeasurement
import SelectedSector.CommonSpin
import SelectedSector.PointPair

/-! The spin and stress tests are imposed once, before any
selection of a central character or of an extraction. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2400000

open NativeSchwartz NativeOriginalB7PhysicalAnnulus947 NativeOriginalB7ShellQuotient947
open NativeOriginalB7WickCartan947
open scoped Classical SchwartzMap FourierTransform
set_option synthInstance.maxHeartbeats 250000
local instance publicShapeAdd : AddCommGroup AnnularShape :=
  Submodule.addCommGroup (R:=ℂ) (M:=SmoothFour) fixedAnnulus
local instance publicShapeMod : Module ℂ AnnularShape :=
  Submodule.module (R:=ℂ) (M:=SmoothFour) fixedAnnulus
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
variable {tb : TensorBasis W} {X : Sites}

def CommonSite.moment (u : CommonSite J P T) (tb : TensorBasis W) (r : ℕ → ℝ) : Prop :=
  ∀ v i, Tendsto (fun n =>
    nativeMeasuredMomentG (annularMeasurement (family T) r v) J.stress n i)
    atTop (𝓝 (u.tests.eval i (Complex.I • tb.axis diagonalRate v)))

theorem CommonSite.annulus (spin : CommonSpin M.a M.z B.matrix tb)
    (fit : ShellOrders (family T) u.tests X.r) (h : u.moment tb X.r) :
    Annulus N O (pullBasis (N.equiv Z) tb) (u.exterior N O hp).tests
      (family (pullSite (N.equiv Z) T)) X.r where
  positive := X.positive
  small := X.small
  law := O.law N spin
  orders := fit.transport (N.equiv Z) T (u.eval N O hp)
  moment v i := by
    simp only [pullSite.moment,u.eval N O hp,map_smul,pullBasis.axis]
    simpa only [map_smul] using h (N.equiv Z v) i

#print axioms XuGap.SelectedSector.CommonSite.moment
#print axioms XuGap.SelectedSector.CommonSite.annulus
end XuGap.SelectedSector
