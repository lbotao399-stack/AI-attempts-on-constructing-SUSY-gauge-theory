import ActualEvenSymCover
import YM.CF.Ione.Jost
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
noncomputable section
namespace YM.CF.Ione.EvenSource
open YM.CF.Ione YM.CF.Scree.EvenSource YM.CF.Vow.EvenSource YM.CF.Larch.EvenSource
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
open Jet Yaw Nor Prism Font Push.AbsoluteSums Wray
variable{n:Side} {P: BudgetPoint}{x y a b h c d:ℝ}{k m:ℕ}
local notation "DN"=>tangD n
local notation "E'"=>SU.group
variable {X D Y Z:Support (More n)}
open Vow Salt
variable (P:BudgetPoint)(s:Sweep n)
local notation "Ta"=> actY s
local notation "HQ"=> (hail_Q s).val
local notation "Φg"=> (Finset (Dwell n))
open Vow Larch
open Bake Lilt Rue Trees
variable (R E:RegBudget n)(F:Pax n)(K:Cusp n)
local notation "T0"=> Sweep n
local notation "Γ"=> (plight_C n)
local notation "Hz"=> Scree.Hub n
-- compensate shift arcs and transfer Mask. Spin lift. kernel-oriented supports.
lemma memoEven (v:Aura n→ℝ)(P:BudgetPoint)(p:AnukEven K v P h)(t:Mono_W K)(hx:0≤h): AnukEven (writ_K K) (pony_R P.order v) P h:=by
 let E:= ∑ s:Sweep n,zeal_F s v; have hu:0≤pack_Q P.order:= by unfold pack_Q strive_E composeCost; positivity
 refine ⟨smul_nonneg (envy n).le (smul_nonneg hu (sum_nonneg fun s _ i=>p.1 (moldA s i))),fun i D x p'=>?_⟩
 unfold pony_R; rw [Pi.smul_apply,Pi.smul_apply, smul_eq_mul,smul_eq_mul, Finset.sum_apply,mul_sum]; let J:= ∑ s:Sweep n,force_V s K
 have hf(s:Sweep n): EvenMedal P i.val D (force_V s K i D) h (pack_Q P.order * zeal_F s v i):=by
    let T:=moldA s i; let X:= actY s D; let W:= K T X; have ht:X.Nonempty:=map_nonempty.mpr x; have hQ:X ⊆ T.val:= map_subset_map.mpr p'; have hp: W=feast_C W:=funext fun V=>(t _ _ ht hQ _).symm
    change EvenMedal P i.val D (turn_V s W) h _; rw [hp]; exact (by rw [pack_Q,mul_assoc]; exact medalEven P i.val D s (p.2 T X ht hQ) hx)
 have hk:=EvenMedal.sumP univ (fun s:Sweep n=> force_V s K i D) _ (fun i _=>hf i)
 let Z:= hk.rum (plight_C n); rw [Real.norm_of_nonneg (envy n).le] at Z; unfold writ_K; rw [Pi.smul_apply,Pi.smul_apply,Finset.sum_apply,Finset.sum_apply]; exact Z
end YM.CF.Ione.EvenSource
