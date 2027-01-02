import ActualEvenContourHues
import ActualEvenCastRemainder
import ActualEvenWispSym
import YM.CF.Vp929.Pre.Ambit
import YM.CF.Vp929.Budget.Read
import YM.CF.Pso.Plight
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
open Vow Salt
open Ione Beau Haro Cascade
open scoped Mew
open Mew
variable {X Y:Type*}{n:Side}{P:BudgetPoint}{h v w:ℝ}{F:RegBudget n}{K:ForceBudget n}{t:Cusp n}
open YM.CF.Scree.EvenSource YM.CF.Vow.EvenSource YM.CF.Ione.EvenSource
open Pressure
open Push.AbsoluteSums Trees Ursell Push.AbsoluteSums.Graph Bake Gas Wray Larch Nor
variable {a s d δ γ:ℝ}{G H:Pax n}
variable (p:0<d)(vx:0≤a)(h':1≤h)
open Wray
-- sweep obligations. elementary linear algebra lemmas.
open Lilt
namespace Cash
variable {F G:Pax n}(τ:Ids n)(pL:MonoEvenQ P h (prominence P) F w)(pA: poise F)
local notation "dF"=> due τ F
include h' pL
lemma charterEven: ∃ L:Aura n→ℝ,(∀ i,‖dF i‖≤L i) ∧ ∀ o:Seat n,tallB L P.B (prominence P) o ≤ w:= by
 obtain ⟨S,T,V⟩:=pL; let U:Orbit n:=(1,τ); have h(i:Aura n): ‖vault_Z (F i U)‖ ≤ S i:= (Complex.abs_re_le_norm _).trans ((YM.CF.norm_entry (F i U).val _ _).trans ((T i).capF h' U (ping_f P _)))
 refine ⟨Mat_R S,fun i=>?_ , labourV S _ _ V⟩; unfold due Mat_R; rw [Pi.smul_apply,norm_smul,Pi.smul_apply, Finset.sum_apply,Finset.sum_apply,Real.norm_of_nonneg (envy n).le]; apply mul_le_mul_of_nonneg_left _ (envy n).le; exact (norm_sum_le ..).trans (sum_le_sum fun j _=> h _)
local notation "fQ"=> Cash.returnV τ P F
include pA
lemma priceRunEven : EvenIncX Utrue (Cash.earn τ P F) P h (reserveT P.power P.order P.B 1*(w+w)) ∧ Packed P h (prominence P) (Cash.owe τ F) w:=by
 obtain ⟨S,T,V⟩:= charterEven h' τ pL; have hc(X:Aura n):Vow.Medal P X.val ∅ (cashV dF X) h (S X):= (Medal.oneT.rum (dF X)).big (by rw [mul_one]; exact T X)
 have hg(x:Aura n):0 ≤ S x:=(norm_nonneg _).trans (T x); refine ⟨?_ ,S,⟨hg,fun i D v l=>Larch.nom_F h' P i _ (hc i) D ⟩,V⟩
 let H:MonoEvenQ P h (prominence P) (F-cashV dF) (w+w):= pL.sub ⟨S,fun i=>EvenMedal.ofNeutral (hc i),V⟩; obtain ⟨L,b,q⟩:=H; exact worthEven P fQ τ (booths τ pA).2 (booths τ pA).1 (zero_le_one.trans h') (fun i=>zenEven P (b i)) q
/-- The scalar pressure tariff never sees a homogeneous charged word at
its linear input. Connected products of two such words may be neutral;
they are not erased before the full FeeD computation. -/
lemma vaultPhaseMinusZero (x:Cipher n): vault_Z (phaseMinus x)=0:=by
  unfold vault_Z
  rw [minus_crumb]
  simp [phaseWeight]
end Cash
end YM.CF.Py.Rate
