import ActualEvenRootsComplex
import ActualEvenForceAdd
import ActualEvenReceiptAdd
import YM.CF.Vp929.Budget.Read
import YM.CF.Continuum.Block
import YM.CF.Continuum.Billhead
import YM.CF.Roots.Bind
import YM.CF.Py.Costs
import YM.CF.Vp929.Analysis.Integrate

/-! Per-site estimate on complex records and holomorphy. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
noncomputable section
namespace YM.CF.Py.Rate
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree Push.SectorMeasure AnalyticBridge.LocalGaussianLaws
open YM.CF.Scree.EvenSource YM.CF.Larch.EvenSource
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
open Ione Beau Haro Cascade Fief VolumeRate
open scoped Mew
variable {K : Teller SU.group} {R : Patch} {L : ChartRatio SU.group} {V : Grace K R L}
variable {d h x a v t : ℝ} {m n B : Side} {U : Grasp V.U B d} {W : GivenX V U}
    {p : BudgetPoint} {Z : PathData SU.group} {F : Corr n} {G : Clip} {I : Interest n}
lemma incEvenComplex {F : RegBudget n} (u : EvenIncX primeU F p h a) (c : ℂ) : EvenIncX primeU (c • F) p h (‖c‖*a) := by
  obtain ⟨f,t,z⟩:= u.weight; refine ⟨⟨‖c‖ • f,fun X=> Roots.EvenSource.súe X _ (t X) _,fun x=>?_⟩,fun _ v=>v.elim⟩
  refine (mul_le_mul_of_nonneg_left (z x) (norm_nonneg c)).trans' (le_of_eq ?_)
  rw [mul_sum]; apply sum_congr rfl; intro i _; split <;> simp only [mul_zero,BudgetPoint.mass,Pi.smul_apply,smul_eq_mul] <;> ring
lemma darkEvenComplex {F : ForceBudget n} (u : EvenDark primeU F p h a) (c : ℂ) : EvenDark primeU (c • F) p h (‖c‖*a) := by
  obtain ⟨f,t,z⟩:= u.weight; refine ⟨⟨‖c‖ • f,fun X=> Roots.EvenSource.dúe X _ (t X) _,fun x=>?_⟩,fun _ v=>v.elim⟩
  refine (mul_le_mul_of_nonneg_left (z x) (norm_nonneg c)).trans' (le_of_eq ?_)
  rw [mul_sum]; apply sum_congr rfl; intro i _; split <;> simp only [mul_zero,BudgetPoint.mass,Pi.smul_apply,smul_eq_mul] <;> ring
lemma grossEven_pm {F:Pair (Corr n)} {j L0:ℕ}
    (u:Both (fun E=>EvenCharged p I j L0 h a E) F):
    (EvenIncX primeU (Pair.plus F).1 p h (a+a) ∧
      EvenDark primeU (Pair.plus F).2 p h (a+a)) ∧
    (EvenIncX primeU (Pair.minus F).1 p h (a+a) ∧
      EvenDark primeU (Pair.minus F).2 p h (a+a)) := by
  have i₁:EvenIncX primeU F.1.1 p h a:=⟨u.1.inc.weight,fun _ v=>v.elim⟩
  have i₂:EvenIncX primeU F.2.1 p h a:=⟨u.2.inc.weight,fun _ v=>v.elim⟩
  have d₁:EvenDark primeU F.1.2 p h a:=⟨u.1.dark.weight,fun _ v=>v.elim⟩
  have d₂:EvenDark primeU F.2.2 p h a:=⟨u.2.dark.weight,fun _ v=>v.elim⟩
  refine ⟨⟨incEvenAdd i₁ ?_,Fixed.Voltage.cloudyEven p primeU d₁ ?_⟩,
    ⟨?_,?_⟩⟩
  · simpa only [Complex.norm_I,one_mul] using incEvenComplex i₂ Complex.I
  · simpa only [Complex.norm_I,one_mul] using darkEvenComplex d₂ Complex.I
  · change EvenIncX primeU (F.1.1 - Complex.I • F.2.1) p h (a+a)
    rw [sub_eq_add_neg,←neg_smul]
    apply incEvenAdd i₁
    simpa only [norm_neg,Complex.norm_I,one_mul] using incEvenComplex i₂ (-Complex.I)
  · change EvenDark primeU (F.1.2 - Complex.I • F.2.2) p h (a+a)
    rw [sub_eq_add_neg,←neg_smul]
    apply Fixed.Voltage.cloudyEven p primeU d₁
    simpa only [norm_neg,Complex.norm_I,one_mul] using darkEvenComplex d₂ (-Complex.I)
end YM.CF.Py.Rate
