import ActualEvenPithLogP
import YM.CF.Pith.Pole
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
noncomputable section
namespace YM.CF.Larch.EvenSource
open YM.CF.Larch YM.CF.Vow.EvenSource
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
-- second grade corrections.L General receipt.One-ball log-tail. split off constants or scalar portal. reserve α budgeting.
open Trees Ursell Push.AbsoluteSums.Graph
open Lilt Bake Vow
variable {F G E Q:Pax n}(Y:Aura n)(V:Orbit n) {A C H W L':Aura n→ℝ}{z u γ δ q v β:ℝ}
-- F - E_oldQ - G_scalar = Paid_H
local notation "N'"=> P.B
local notation "wP"=> (P.supportExponent+1)
variable (α:ℝ)(hu:1 ≤α)(ht:Ready Palot.stern P.B A (P.supportExponent+1+1) γ δ q)(hy:1 ≤ h)(Z:GrainP G)
variable (u0:∀ X,EvenMedal P X.val ∅ (F X) h (A X))(hv: ∀ X,EvenMedal P X.val ∅ (G X) h (A X))(hp:∀ X,EvenMedal P X.val ∅ (F X-G X) h (α⁻¹*A X))(WDX:∀ X:Aura n,EvenMedal P X.val ∅ (F X-G X-E X) h (W X))
include ht hy hv
lemma moonEven(i:Aura n): EvenMedal P i.val ∅ (branch_P G i) h (A i+spanD i A 0):=by
 have hx:= Vow.glomM (m:=0) i ht (show 0 ≤ P.supportExponent+1+1 from (add_pos (add_pos P.exponent_pos zero_lt_one) zero_lt_one).le)
 refine (hv i).plus (?_:EvenMedal P i.val ∅ (funge i G 0 1) h (spanD i A 0)); apply EvenMedal.big (a:=∑ j:Tuple (Aura n) 1, sepV A i 0 ⟨1,j⟩) (EvenMedal.sumP _ _ _ (fun j _=>ponderEven i ⟨1,j⟩ hy hv 0))
 rw [spanD,hx.tsum_sigma]; let V(k:ℕ):= ∑ j:Tuple (Aura n) k, sepV A i 0 ⟨k,j⟩; simp_rw [tsum_fintype]; have hu: Summable V:=by simpa only [tsum_fintype] using hx.sigma
 exact hu.le_tsum 1 (fun j _=> sum_nonneg fun u _=> (ponderEven i ⟨j,u⟩ hy hv 0).wage (zero_le_one.trans hy))
omit ht hy hv
-- packaging.Struct: admiss receipts. includes real constants. Costs A all, full budget. a.S consumes.P.pot. Good for Pole.Beta.H.Th.Audit.
local notation "θ"=> (degreePrice P.B γ 1)
structure EvenWisp (P:BudgetPoint)(F E:Pax n)(h γ c d:ℝ):Prop where
 keep:∃ (G R: Pax n)(L C A: Aura n→ ℝ), GrainP G ∧ Ready Palot.stern P.B A (P.supportExponent+1+1) γ 1 (degreePrice P.B γ 1) ∧ (∀ i,EvenMedal P i.val ∅ (F i) h (A i)) ∧ (∀ i,EvenMedal P i.val ∅ (G i) h (L i)) ∧ (∀ i,EvenMedal P i.val ∅ (R i) h (C i)) ∧ (∀ o:Seat n,tallB L P.B (P.supportExponent+1+1) o ≤ c)∧ (∀ o:Seat n,tallB C P.B (P.supportExponent+1+1) o ≤ d) ∧ (∀ (i:Aura n)(v:Orbit n), visible P i.val ∅ v.1 → FeeD P F i v= G i v + E i v+R i v) ∧ Bake.Turf R
variable (Lx v0 vV:ℝ)(kh:∀ X,EvenMedal P X.val ∅ (F X) h (H X))(lf:∀ X,EvenMedal P X.val ∅ (E X) h (L' X))(hL:∀ o:Seat n,tallB H P.B (P.supportExponent+1+1+1) o ≤ Lx)(hℓ:∀ o:Seat n,tallB L' P.B (P.supportExponent+1+1+1) o ≤ v0)(hz:∀ o:Seat n,tallB W P.B (P.supportExponent+1+1+1) o ≤ vV)(γt:0 <γ)(κt:degreePrice P.B γ 1 < 1)(ha:Lx+α*(vV+v0)≤ γ)(p:Turf F)(s:Turf E)
include hy Z hu WDX kh lf hL hℓ hz γt κt ha p s
lemma soarEven: EvenWisp P F E h γ (γ+ γ*θ^0*(1-θ)⁻¹) (Caph α vV θ γ):=by
 let A:= H + α • (W+L'); let hR:= zero_le_one.trans hy; have hz0(X:Aura n):0 ≤ W X:=(WDX X).wage hR; have hv(X:Aura n): 0 ≤ L' X:=(lf X).wage hR; have hQ(X:Aura n):0≤ H X:=(kh X).wage hR; have h'X(i):0≤ W i+L' i:=add_nonneg (hz0 _) (hv _); let ht:=zero_le_one.trans hu; have he(X:Aura n): 0 ≤ A X:= add_nonneg (hQ _) (mul_nonneg ht (h'X _))
 have h2(X): Vow.EvenSource.EvenMedal P X.val ∅ (F X-G X) h (W X+L' X):=by simpa using (WDX X).plus (lf X)
 have hb(i): Vow.EvenSource.EvenMedal P i.val ∅ (F i) h (A i):=(kh i).big (le_add_of_nonneg_right (mul_nonneg ht (h'X _))); have hp(i): Vow.EvenSource.EvenMedal P i.val ∅ (G i) h (A i):=by
    let h:= h2 i; rw [show G i= F i+-(F i-G i) by abel]; refine ((kh i).plus h.negT).big (add_le_add_right ?_ _) -- tune side
    exact le_mul_of_one_le_left (h'X _) hu
 have hg(i): Vow.EvenSource.EvenMedal P i.val ∅ (F i-G i) h (α⁻¹*A i):=by
    refine (h2 i).big ?_; rw [inv_mul_eq_div]; apply (le_div_iff₀ (zero_lt_one.trans_le hu)).mpr; exact (mul_comm ..).trans_le (le_add_of_nonneg_left (hQ _))
 have hT(o:Seat n): tallB A P.B (P.supportExponent+1+1+1) o ≤ γ:=by unfold A; rw [tall_add,tall_s,tall_add]; exact (add_le_add (hL _) (mul_le_mul_of_nonneg_left (add_le_add (hz _) (hℓ _)) ht)).trans ha
 have hx:= ready_x γt κt he hT; let L:= A+(fun i:Aura n=>spanD i A 0)
 refine ⟨⟨branch_P G,taper_R F G E P,L,Cap_p A W α,A,stem_P Z,hx,hb,moonEven hx hy hp,stickEven α hu hx hy hb hp hg WDX,fun i=>?_ ,fun i=>yearsEven α hu hx hy hb hp hg WDX i (hz _),fun i v t=>toneEvenLog v hx hy hb i t, taro_v p (fun i v V=>by obtain ⟨x,H⟩:= Z i; rw [H]) s⟩⟩ -- arg order v preced
 unfold L; rw [tall_add]; exact add_le_add ((tall_m A he (le_add_of_nonneg_right zero_le_one) i).trans (hT i)) (thinX hx (add_pos (add_pos P.exponent_pos zero_lt_one) zero_lt_one).le i 0)
end YM.CF.Larch.EvenSource
