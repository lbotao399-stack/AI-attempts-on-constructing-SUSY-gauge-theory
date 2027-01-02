import FixedLiteralCompleteRead
import NativeSoftFrame
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YM.CF.Py.FixedCollar
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree Push.SectorMeasure AnalyticBridge.LocalGaussianLaws
open CF.Appel CF.Newt CF.Char CF.Neige CF.Summit Next Next.Fluctuations Next.SectorChange Next.SectorChange.Rows Next.SectorChange.Wisps Next.SectorChange.Schur MultiNext.SignedSource Lyre Banjo Analysis Pressure AnalyticBridge.MarginalMultiplier3b1d PatchReads SectorNext.Remainder SectorNext.Remainder.Scales Planned.AtomRegular Extra.Iteration Extra.Iteration.Scales
open Skye Scree
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Kronecker Classical Matrix.Norms.L2Operator
open AnalyticBridge.Annulus1AD Ac Esti
open Atala Forge Cloak Rill Hive Fock Stilo Palot Scion
open Cube Lat Tenant Tulip
open Pastry Hake Levier Urn Peaks Fock Laic Branch Drapes
attribute [local instance] opCStarAlgebra
open Rush Scroll Paige Vault Phase Acorn Spire
attribute [local instance] opCStarAlgebra
open Tarn Cay Slate Esti Cour Hest Arena Reine Kennel Facet Broc Pec Push.SectorMeasure.Oriented
open Hom Vale Vale.Grace Next.Free Thera Nacre Dial Fock
open Tye Lich Stake Pail Pail.Dew

open Pyx Girt

open Paper
open scoped ComplexOrder
open CF.SplitFlag.SoftStart
variable {K : Teller SU.group} {R : Patch} {L : ChartRatio SU.group}
    {V : Grace K R L} {d : ℝ} {N B m : Side}
    {U : Grasp V.U B d} {W : GivenX V U}
    (J : Robes N V W) {q : Chi}
    {S : Cape m B R.L} (l : ℕ) (H : Rate.CanCape J q m S)
    (r β : ℝ)


/-- The actual paid Roof supplies the physical raw guard on every
nonzero fixed-collar field, independent of the running threshold
and actual auxiliary labels. -/
lemma selected_roof_guard (hr : 0<r) (hk : r<J.k)
    (y : Orbit (cell m B R.L l))
    (hy : fixedWeight cutoffPlateau r β y.1≠0) : Guard y.1 d := by
  have hflags := fixedWeight_unflagged cutoffPlateau hr hk
    (fun t ht=>plateau_zero ht) β y.1 hy
  let roof := (H l).paid
  have hraw : S l y=y.1 := funext fun i=>roof.lamp y.1 y.2 i (by simp [hflags])
  exact hraw ▸ (roof.paid y).shrink J.hr.le

/-- Final normalized literal receiver at the actual geometric scale,
without additional period, support, or denominator assumptions. The
only open input here is the separately certified selected start AE law.
The source code remains native-replay pending. -/
theorem actual_selected_expectation (hr : 0<r) (hk : r<J.k)
    (hsmall : r≤1/1000)
    (F : Paper.GaugeField ((cell m B R.L l)*2)→Paper.Grassmann (cell m B R.L l))
    (hF : Paper.Tame F)
    (start : Orbit (cell m B R.L l)→Phys (cell m B R.L l))
    (hstart : start =ᵐ[city (cell m B R.L l)]
      physicalRef (U:=U) (m:=m) l cutoffPlateau r β) :
    let N := cell m B R.L l
    let vac := ∫ y,Paper.FixedLiteralMark.read N 1 (start y) ∂city N
    let obs := ∫ y,Paper.FixedLiteralMark.read N (F (Paper.CityLiteralRead.literalize y)) (start y) ∂city N
    0<vac ∧ obs/vac = Paper.expectation β (Paper.physicalCutoff r) F := by
  exact Paper.FixedLiteralCompleteRead.selected_expectation U
    (J.gran.trans (H l).size) r β hr hsmall F hF start hstart
    (selected_roof_guard J l H r β hr hk)

end YM.CF.Py.FixedCollar
