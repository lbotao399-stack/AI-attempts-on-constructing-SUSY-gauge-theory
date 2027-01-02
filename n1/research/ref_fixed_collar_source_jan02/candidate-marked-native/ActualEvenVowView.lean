import ActualEvenMedalMove
import YM.CF.Vow.Grow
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
open Rue Trees
variable {F G: Pax n}{K:Cusp n}{f g: Copy n}
variable (U: Orbit n)
def march (P:BudgetPoint) (o:Aura n)(f:Copy n)(U:Orbit n):= if pingS P.threshold o.val U.1 then f U else 0
abbrev paysS (Y:Aura n)(f:Copy n): Pax n:= Pi.single Y f
lemma emberT(p:BudgetPoint)(S:Aura n)(f:Copy n): coldE p (paysS S f) U=march p S f U:=by
 unfold coldE march paysS; rw [sum_filter]; rw [sum_eq_single S]; · rw [Pi.single_eq_same]
 · intro i _ g; rw [Pi.single_eq_of_ne g]; split <;> rfl
 simp
abbrev raceB (P:BudgetPoint)(x:Aura n): Set (Orbit n):={U|pingS P.threshold x.val U.1}
lemma march_f (s: FleetS P.threshold U.1)(x:Aura n)(F:Copy n) : march P x F U=if Disjoint (flags P.threshold U.1) x.val then F U else 0:=by
 unfold march; split_ifs with u v v <;> try rfl
 · exact False.elim (v (ping_le u).symm)
 exact False.elim (u ((shoreK _ _ s _).1 v.symm))
local notation "Ω"=> flags P.threshold U.1
lemma flickEven (x z:Aura n)(p:x.val⊆z.val)(t:0≤h)(v:EvenMedal P x.val ∅ f h d) (D:Support (More n)):EvenMedal P z.val D (flick x f D) h d:=by -- tune d
 unfold flick; split; rename_i q
 · apply v.stretchB p (empty_subset D); intro i w; simp only [sdiff_empty] at w; exact mem_sdiff.mpr ⟨p w,fun k=> Finset.disjoint_left.mp q k w⟩
 exact EvenMedal.zeroT.big (v.wage t)
lemma migrateEven {I:Type*} (S:I→Aura n)(G:I→Support (More n) → Copy n)(N:Finset I)(w:I→ℝ)(p:D.Nonempty)(t:∀ i∈ N,∀ (D:Support (More n)),D.Nonempty→D⊆ (S i).val→ EvenMedal P (S i).val D (G i D) h (w i))(x:Aura n)(v:D⊆x.val): EvenMedal P x.val D ((∑ i∈N,chasmR (S i) (G i)) x D) h (∑ i∈ N, if S i=x then w i else 0):=by
 simp only [Finset.sum_apply]; apply EvenMedal.sumP; intro i u; by_cases g:S i=x; · subst x; rw [if_pos rfl, chasmR,Pi.single_eq_same]; exact t i u D p v
 rw [if_neg g,chasmR,Pi.single_eq_of_ne (Ne.symm g)]; exact EvenMedal.zeroT

end YM.CF.Vow.EvenSource
