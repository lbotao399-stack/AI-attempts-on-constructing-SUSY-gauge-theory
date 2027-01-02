import YM.CF.Vow.Fair
import ActualEvenArms
import ActualEvenMedal
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
noncomputable section
namespace YM.CF.Vow.EvenSource
open YM.CF.Vow YM.CF.Scree.EvenSource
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
variable {X D Y Z:Support (More n)}{U:Pane n}
-- all seeds use child scales $Y∈H$. cost numerator.Post.S.Unit. equations read even if paux markers.H.St.
open Trees
variable {K W:Cusp n}
variable {C:blazeK n}{G:Aura n→ℝ}
variable(S:Aura n)(T:Finset (Palot.Duo (More n))) (p:D⊆S.val)
include p
variable (j: EvenArmsK P K C h)(G':∀ i:Aura n,∀ D:Support (More n),D ⊆ i.val → EvenMedal P i.val D (W i D) h (G i))
include j
lemma enoughEven (V:Orbit n)(g:gemB D K W T (beamH S.val) V ≠0): lumpD T D S ∧ inspected D⊆ S.val ∧ D⊆ flags P.threshold V.1:=by
 rw [gear_v] at g; split at g; swap; · exact False.elim (g rfl)
 rename_i h
 have ht(y:Aura n)(t:y∈T.toLeft): inspected (D∩y.val)⊆ y.val ∧ D∩y.val ⊆ flags P.threshold V.1 := by
    let Y:= D∩y.val
    have hp:K y Y V≠0:=by
       intro z; apply g; rw [Pi.mul_apply,Finset.prod_apply,prod_eq_zero t z, zero_mul]
    let P:= j.claim y Y (stun_v S T h y t).1 inter_subset_right; exact ⟨by_contra fun g=> hp ((congrFun (P.readV g) V).trans rfl), P.litK V hp⟩
 have hh:=deck_r S T p h
 refine ⟨h,fun i y=>?_ ,fun i u=>?_⟩
 · rcases mem_union.mp y with z|z; exact p z
   obtain ⟨k,-,z⟩:= mem_biUnion.mp z; split at z; rename_i g'; · exact False.elim (notMem_empty _ z)
   rename_i u; obtain ⟨x,t,c⟩:= not_disjoint_iff.mp u; obtain ⟨m,e,b⟩:= hh x t; refine (stun_v S T h m e).2 ((ht m e).1 (mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _, ?_⟩))); rw [if_neg fun w=> Finset.disjoint_left.mp w b c]; exact z
 obtain ⟨v,w,s⟩:= hh i u; exact (ht v w).2 s
include G'
lemma themeEven (hy:0 ≤ h): EvenMedal P S.val D (gemB D K W T (beamH S.val)) h (pill S C G D T) :=by
 rw [gear_v,pill]; split_ifs with t
 · refine EvenMedal.cross (EvenMedal.prodP _ _ _ (fun i q=> ?_) hy) (EvenMedal.prodP _ _ _ (fun i q=> ?_) hy) hy
   · obtain ⟨y,g⟩:= stun_v S T t i q; exact (j.price i (D∩i.val) y inter_subset_right).stretchB g inter_subset_left (grantP S p _ g)
   let w:= strum_v S T t i q; exact (G' i (D∩i.val) inter_subset_right).stretchB w inter_subset_left (grantP S p _ w)
 exact EvenMedal.zeroT
omit p
lemma trialsEven (t:0 ≤ h): EvenArmsK P (glowV K W) (windF C G) h:=by
 refine ⟨fun i D v p=> ?_ ,fun i D v p=>?_ ⟩
 · unfold glowV windF; rw [if_pos p]; exact EvenMedal.sumP _ _ _ (fun T _=> themeEven i T p j G' t)
 have he(V:Orbit n)(w:glowV K W i D V≠0): inspected D ⊆ i.val∧ D ⊆ flags P.threshold V.1:=by
    unfold glowV mintF at w; rw [if_pos p,Finset.sum_apply] at w; obtain ⟨T,-,g⟩:=exists_ne_zero_of_sum_ne_zero w; exact (enoughEven i T p j V g).2
 exact ⟨fun v=> funext fun i=> by by_contra l; exact v (he i l).1,fun V t=> (he V t).2⟩
end YM.CF.Vow.EvenSource
