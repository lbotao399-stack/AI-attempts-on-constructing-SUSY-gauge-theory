import ActualEvenMedal
import ActualEvenForceCore
import YM.CF.Vp929.Contour.Halo
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
noncomputable section
namespace YM.CF.Py.Rate
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree Push.SectorMeasure AnalyticBridge.LocalGaussianLaws
open Skye Scree
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Kronecker Classical Matrix.Norms.L2Operator ComplexConjugate
open Forge Rill Hive Fock Stilo Palot Scion
open Cube Lat Tenant Tulip
open Pastry Hake Levier Urn Peaks Fock Laic Branch Drapes
open Rush Scroll Paige Vault Phase Acorn Spire
attribute [local instance] opCStarAlgebra
open YM.CF.Scree.EvenSource YM.CF.Vow.EvenSource
open Vow Salt
open Ione Beau Haro Cascade
open scoped Mew
open Mew
variable {X Y:Type*}{n:Side}{P:BudgetPoint}{h v w:ℝ}{F:RegBudget n}{K:ForceBudget n}{t:Cusp n}
open Pressure
open Ascent Wray Jet Larch
variable {c:Book X}{d:Book Y}{g:Looks X}{g':Looks Y}
open Push.AbsoluteSums Trees
abbrev DuesEven(Q:Sweep n→Prop)(P:BudgetPoint)(h:ℝ): Book (RegBudget n):=fun x=> EvenIncX Q x P h
abbrev DarkEvenQ(Q:Sweep n→Prop)(P:BudgetPoint)(h:ℝ): Book (ForceBudget n):=fun x=> EvenDark Q x P h
abbrev MonoEvenQ (P:BudgetPoint)(h a:ℝ): Book (Pax n):=fun v b=>∃ x:Aura n→ℝ,(∀ i, EvenMedal P i.val ∅ (v i) h (x i)) ∧ ∀ o:Seat n, tallB x P.B a o≤ b
abbrev PackedEven (P:BudgetPoint)(h a:ℝ): Book (Cusp n):=fun K b=>∃ x:Aura n→ℝ, AnukEven K x P h ∧ ∀ o:Seat n, tallB x P.B a o≤b
abbrev MarkedEven (P:BudgetPoint)(h a:ℝ): Book (Cusp n):=fun K b=> ∃ x:blazeK n,(∀ i:Aura n,∀ D∈ fullD i, EvenMedal P i.val D (K i D) h (x i D)) ∧ ∀ o:Seat n, tallB (Vow.hymn x) P.B a o≤ b
lemma MonoEvenQ.partEven {a v:ℝ}{A:Pax n}(p:MonoEvenQ P h a A v)
    (u:1≤h)(ha:0≤a)(i:Aura n): EvenMedal P i.val ∅ (A i) h v := by
  obtain ⟨x,t,v⟩:=p
  exact (t i).big (soleCash ha i (fun i=> (t i).wage (zero_le_one.trans u)) v)
end YM.CF.Py.Rate
