import ActualPaidRoofRead
import CommonReference
import NativeSoftFactory
import LiteralMarksTame
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YM.CF.Py.Rate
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
open Ione Beau Haro Cascade Fief VolumeRate Branch
open scoped Mew

open WilsonStartup SplitFlag SoftStart Branch
open scoped ComplexOrder
variable {K : Teller SU.group} {R : Patch} {L : ChartRatio SU.group} {V : Grace K R L}
variable {d h x delay : ℝ} {D C R0 : ℝ → ℝ} {m m' N B : Side} {U : Grasp V.U B d} {W : GivenX V U} {J : Robes N V W} {q : Chi}
  {P : Prescription R B} {N0 k : ℕ}

/-- For the actual selected real branch and the certified fixed physical
start, literal source reads take place on precisely its own β and raw
gauge density. There is no comparison to the previous hard selected
family and no independently chosen volume denominator. -/
theorem selected_reference_literal_read (A : Branch W m k x N0)
    (a : A.Bon J q h D delay) (b : Bet k) (hb : A.RealQ b)
    (r : ℝ) (hr : 0<r) (hk : r<J.k) (hsmall : r≤1/1000)
    (H : ReferenceStart A (collarReference U (traceCollar cutoffPlateau r)))
    (F : Paper.GaugeField ((cell m B R.L k)*2)→Paper.Grassmann (cell m B R.L k))
    (hF : Paper.Tame F) :
    let β := (b.read k).re
    let N := cell m B R.L k
    let start := denZ (A.gram P b k) U (A.loom k)
    let vac := ∫ y,Paper.FixedLiteralMark.read N 1 (start y) ∂city N
    let obs := ∫ y,Paper.FixedLiteralMark.read N (F (Paper.CityLiteralRead.literalize y)) (start y) ∂city N
    0<vac ∧ obs/vac=Paper.expectation β (Paper.physicalCutoff r) F := by
  have hstart := represents_of_referenceStart P A _ H b hb
  change denZ (A.gram P b k) U (A.loom k) =ᵐ[city (cell m B R.L k)]
    CF.Py.FixedCollar.physicalRef (U:=U) (m:=m) k cutoffPlateau r (b.read k).re at hstart
  exact CF.Py.FixedCollar.actual_selected_expectation (U:=U) (m:=m)
    J k a.can.cape r (b.read k).re hr hk hsmall F hF _ hstart

/-- The exact target finite latticeField product, with original −6
bilinear subtraction and all strength rows in their declared order.
The native rawMap is not evaluated on a different renormalization
matrix or an altered source support. -/
def literalWordAt {N : Side} {p : ℕ} (Z : Matrix Paper.Field Paper.Field ℂ)
    (l : Fin p→Paper.Field) (xs : Fin p→Paper.Lattice N)
    (U : Paper.GaugeField (N*2)) : Paper.Grassmann N :=
  (List.ofFn fun i=>∑ g,Z (l i) g • Paper.latticeField (xs i) U g).prod

lemma literalWordAt_tame {N : Side} {p : ℕ} (Z : Matrix Paper.Field Paper.Field ℂ)
    (l : Fin p→Paper.Field) (xs : Fin p→Paper.Lattice N) :
    Paper.Tame (literalWordAt Z l xs) := by
  have h := Paper.LiteralMarksTame.literal_ordered Z (List.ofFn fun i=>(xs i,l i))
  unfold literalWordAt
  simp only [List.map_ofFn,Function.comp_def] at h
  exact h

/-- All exact finite target latticeCorrelations at the selected
geometric top, including coincident and arbitrary mixed mark orders.
The later continuum transport still must prove the appropriate
normalization/estimates for these same native read functions. -/
theorem selected_reference_lattice_correlation (A : Branch W m k x N0)
    (a : A.Bon J q h D delay) (b : Bet k) (hb : A.RealQ b)
    (r : ℝ) (hr : 0<r) (hk : r<J.k) (hsmall : r≤1/1000)
    (H : ReferenceStart A (collarReference U (traceCollar cutoffPlateau r)))
    (spacing : ℝ) (Z : Matrix Paper.Field Paper.Field ℂ)
    {p : ℕ} (l : Fin p→Paper.Field) (f : (Fin p→Paper.Space)→ℂ) :
    let β := (b.read k).re
    let N := cell m B R.L k
    let start := denZ (A.gram P b k) U (A.loom k)
    let vac := ∫ y,Paper.FixedLiteralMark.read N 1 (start y) ∂city N
    (∑ xs : Fin p→Paper.Lattice N,(spacing:ℂ)^(4*p) * f (fun i=>Paper.position spacing (xs i)) *
      ((∫ y,Paper.FixedLiteralMark.read N (literalWordAt Z l xs
        (Paper.CityLiteralRead.literalize y)) (start y) ∂city N)/vac)) =
      Paper.latticeCorrelation spacing β (Paper.physicalCutoff r) Z l f := by
  unfold Paper.latticeCorrelation
  apply Finset.sum_congr rfl
  intro xs _
  have h := selected_reference_literal_read (P:=P) A a b hb r hr hk hsmall H
    (literalWordAt Z l xs) (literalWordAt_tame Z l xs)
  dsimp only at h ⊢
  rw [h.2]
  rfl

end YM.CF.Py.Rate
