import SelectedSector.PullRelations
import SelectedSector.PullSite
import SelectedSector.Annulus

/-! Keep the spectator cutoff, the radial volume and all four
Cartesian stress terms at each finite radius. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2600000

open NativeSchwartz NativeOriginalB7PhysicalAnnulus947 NativeOriginalB7ShellQuotient947
open NativeOriginalB7WickCartan947 NativeOriginalFreeSpectator947
open scoped Classical SchwartzMap FourierTransform
set_option synthInstance.maxHeartbeats 250000
local instance movedShapeAdd : AddCommGroup AnnularShape :=
  Submodule.addCommGroup (R:=ℂ) (M:=SmoothFour) fixedAnnulus
local instance movedShapeMod : Module ℂ AnnularShape :=
  Submodule.module (R:=ℂ) (M:=SmoothFour) fixedAnnulus
variable {W V I : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] W) {p : Separated I V} {p₀ : Separated I W} {z : ℕ → I → ℂ}
    {r : ℕ → ℝ}
variable (T : SiteData I W)

theorem pullSite.measurement (r : ℕ → ℝ) (y : V) (h : AnnularShape) (v : V)
    (n : ℕ) (i : ProbeIndex I) :
    annularMeasurement (SelectedSector.family (pullSite e T)) r y h v n i =
      annularMeasurement (SelectedSector.family T) r (e y) h (e v) n i := by
  rw [annular_read,annular_read]
  by_cases a : siteFits (SelectedSector.family T) i (r n)
  · rw [shape_read (A₀:=SelectedSector.family (pullSite e T)) a,shape_read a]
    simp only [siteResponse,pullSite.family]
  · have b : ¬siteFits (SelectedSector.family (pullSite e T)) i (r n) := a
    rw [shapeReading,dif_neg b,shapeReading,dif_neg a]
    rfl

theorem pullSite.wick (U : SpinStress W) (j k : Fin 4) :
    e (wickCartesianStress (actualPullSpinStress e U) j k) = wickCartesianStress U j k := by
  rw [wickCartesianStress_fromUpper,wickCartesianStress_fromUpper,map_smul,
    actualPullSpinStress_upper]

theorem pullSite.moment (r : ℕ → ℝ) (y : V) (U : SpinStress W)
    (n : ℕ) (i : ProbeIndex I) :
    nativeMeasuredMomentG (annularMeasurement (SelectedSector.family (pullSite e T)) r y)
        (actualPullSpinStress e U) n i =
      nativeMeasuredMomentG (annularMeasurement (SelectedSector.family T) r (e y)) U n i := by
  simp only [nativeMeasuredMomentG,Pi.smul_apply,Finset.sum_apply,Pi.sub_apply,
    Pi.add_apply,pullSite.measurement,pullSite.wick]

theorem ShellOrders.transport {p : Separated (ProbeIndex I) V} {p₀ : Separated (ProbeIndex I) W}
    (read : ∀ i v, p.eval i v = p₀.eval i (e v))
    (h : ShellOrders (SelectedSector.family T) p₀ r) :
    ShellOrders (SelectedSector.family (pullSite e T)) p r := by
  intro f v y
  simp only [pullSite.measurement]
  exact (h f (e v) (e y)).transport e read

#print axioms XuGap.SelectedSector.pullSite.measurement
#print axioms XuGap.SelectedSector.pullSite.wick
#print axioms XuGap.SelectedSector.pullSite.moment
#print axioms XuGap.SelectedSector.ShellOrders.transport
end XuGap.SelectedSector
