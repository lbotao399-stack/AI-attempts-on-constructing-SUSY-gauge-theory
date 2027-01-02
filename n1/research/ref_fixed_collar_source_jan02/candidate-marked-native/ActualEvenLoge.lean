import ActualEvenLogAsset
import YM.CF.Vow.Loge
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
noncomputable section
namespace YM.CF.Vow.EvenSource
open YM.CF.Vow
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
variable {X D Y Z:Support (More n)}{U:Pane n}
local notation "Ink" n=> Hake.Raid (Dwell n)
open Trees Ursell Push.AbsoluteSums.Graph Gas
variable {F:Pax n}{Q:Aura n→ℝ}(Xq:Aura n)(p:Clusters (Aura n))(V:Orbit n)
variable (hp:1≤h)(hQ:∀ i,EvenMedal P i.val ∅ (F i) h (Q i))
include hp hQ
lemma ponderEven(m:ℕ) : EvenMedal P Xq.val ∅ (sta F Xq m p) h (sepV Q Xq m p):=by
 unfold sta sepV; split_ifs with x; swap; · exact EvenMedal.zeroT
 obtain ⟨rfl,e⟩:= x -- trouble subst p? x eq xq=tide
 unfold guava Ursell.clusters; rw [mul_div_right_comm]; -- tune
 have hx:= EvenMedal.prodP (P:=P) (X:=(tideU p).val) (D:=∅) univ (fun i=>F (p.2 i)) (fun i=>Q (p.2 i)) (fun i _=> (hQ _).stretchB (rimY p i) (Subset.refl _) (by simp only [sdiff_empty]; exact rimY p i)) (zero_le_one.trans hp)
 refine EvenMedal.big (hx.rum _) ?_; rw [norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)] -- tune
variable {B:ℕ}{γ δ q:ℝ}(t:Ready stern B Q a γ δ q)(hb:0≤a)
omit hp hQ
variable {B:ℕ}{γ δ q:ℝ}(t:Ready stern B Q a γ δ q)(hb:0≤a)
include t hb hQ hp
lemma glenEven (m:ℕ) : EvenMedal P Xq.val ∅ (spinD P Xq F m) h (spanD Xq Q m):=by
 have hp':= glomM (m:=m) Xq t hb; unfold spanD; rw [hp'.tsum_sigma] -- tune
 simp_rw [tsum_fintype]; unfold spinD; apply vautEven (fun i=> EvenMedal.sumP _ _ _ (fun j _=> ponderEven Xq ⟨i,j⟩ hp hQ m)) _ hp; simpa using hp'.sigma
-- exact Vol.B.
lemma spiritEven (s:visible P Xq.val ∅ V.1)(m:ℕ) : spinD P Xq F m V=∑' i:Clusters (Aura n), sta F Xq m i V:=by
 let W(i:ℕ):= funge Xq F m i; unfold spinD lasting zenS; rw [if_pos s]; obtain ⟨i,w,l⟩:=s
 have ht(p):‖sta F Xq m p V‖ ≤ sepV Q Xq m p:=by rw [(ponderEven Xq p hp hQ m).same V (i,V.2) l (fun _ _=>rfl)]; exact (ponderEven Xq p hp hQ m).capF hp _ w
 have hh:Summable (fun p=> ‖sta F Xq m p V‖):=(glomM Xq t hb).of_nonneg_of_le (fun i=> norm_nonneg _) ht
 rw [hh.of_norm.tsum_sigma] -- tune
 simp [funge]
end YM.CF.Vow.EvenSource
