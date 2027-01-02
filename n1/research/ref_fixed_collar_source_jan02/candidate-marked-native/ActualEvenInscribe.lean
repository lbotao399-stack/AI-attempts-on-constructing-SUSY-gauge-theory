import ActualEvenSeeds
import YM.CF.Vp929.Pre.Inscribe
import YM.CF.Vp929.Contour.Paths
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 24000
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
open Ione Beau Haro Cascade Fief
open scoped Mew

open Wray Oath Feu Feu.Corset Nor Yaw Pig Oise Jade Plume Push.AbsoluteSums
open Trees Lich.Muster Jet
set_option linter.flexible false
variable {K : Teller SU.group} {R : Patch} {L : ChartRatio SU.group} {V : Grace K R L}
open Eire Girt
open VolumeRate
variable {d:ℝ} {m n N B : Side} {U : Grasp V.U B d} {W : GivenX V U} {J : Robes N V W} {q : Chi}
variable {A C' Pay h ρ f ff ag Cg x β β' : ℝ} {D : Treaty J q A C' Pay h ρ} {c:Estimate}
variable {w:Location (R:=R) B m n} {p p' : BudgetPoint}
namespace Pitching
local notation "G5"=> SU.group
local notation "S'"=> w.step V
local notation "ι" => Scree.mid m B
local notation "η" => Scree.mid n B
local notation "z'" => (coming D.Z 105 5*radiusB x)
variable {o : Pitching w D x}
local notation "Bs" v:max F:max => base (q:=q) (J:=J) (w:=w) p' v F
local notation "Ys" β:max F:max=> Pitching.input (V:=V) (w:=w) p' β F
local notation "Xs" β:max => Pitching.start (V:=V) (w:=w) p β
local notation "A'"=> o.muster
local notation "P'"=> D.pilot
local notation "Up" v:max=> (tint_z o.muster v)
local notation "Jq"=> (w.Φ (V:=V))
local notation "F₁"=> Folk S' z' (Words S')
local notation "V_"=> Troupe S' z' (Words S')
local notation "Xo" => Hos S' z'

open Lich Iva
variable {F:Corr (Scree.mid n B)}
variable {Pν: ↥(Sil (w.step V) (coming D.Z 105 5*radiusB x))}{N0:ℕ}
local notation "Δ"=> (o.muster.post+90)*radiusB x
local notation "Ξ"=> (o.muster.loft+o.muster.post+200)*radiusB x
local notation "D'"=> Dwell ι
local notation "Xp"=> (stake (n:=LeanV (Tulip.Single (Scree.mid m B))) h)
local notation "FX"=> F₁→Raid (Dwell (Scree.mid m B))
open Engine Engine.Basin Engine.Docket Dialect
local notation "T_"=> Troupe S' z' (Words S')
local notation "Lo"=> Palot.leaf (Site (Domain m B))
local notation "De"=> T_→ Lo→ Raid D'
local notation "PZ"=> T_→Lo→ Orbit ι→ Cipher ι
local notation "oWell"=> o.muster
local notation "Loχ"=> Palot.leaf (Site (Domain m B))
local notation "Px"=> V_→Loχ→ Orbit ι→ Cipher ι
local notation "Kx"=> V_→ Loχ→ Raid (Scree.Dwell ι)
open Vow Bake Salt Stax Sour Larch
local notation "Θ'" t:max=> (cook S' (Finset.toLeft t)).flags
local notation "δ_"=> (cipherK J.n)
local notation "U_"=> (fullD (n:=ι))
variable {t bL σ κ Bv:ℝ}{nₐ:ℕ}{pW:WindV K.j 2}
variable {Z:Cellar N0 o p p' c f ag Cg} {M:Climate D.pilot R c x t bL σ κ ag Cg Bv nₐ}
namespace Focus
variable (Uq:Focus Z M pW ff)(Ty:Ids (Scree.mid m B))
local notation "Upp"=> ((tolQ p).supportExponent)
variable (Q:β∈ Year R x)(hF:Charged p' w.input K.j R.L.val h f F)
local notation "Ys'"=> Ys β F
local notation "Υ'"=> Xs β
local notation "F_"=> (Z.toLid.crew β Q).1
variable {Lz:Troupe (w.step V) (coming D.Z 105 5*radiusB x) (Words (w.step V))→ Aura (Scree.mid m B)→ Orbit (Scree.mid m B)→Cipher (Scree.mid m B)}{Cp:Troupe (w.step V) (coming D.Z 105 5*radiusB x) (Words (w.step V))→ Aura (Scree.mid m B)→ Raid (Scree.Dwell (Scree.mid m B))}

section
open Mew
local notation "pxz"=> Pair PZ
variable {S:Set ℂ}{Y:ℂ→Pair (Troupe (w.step V) (coming D.Z 105 5*radiusB x) (Words (w.step V)) → Aura (Scree.mid m B) → Orbit (Scree.mid m B) → Cipher (Scree.mid m B))}
variable {U₁:Set ℂ}(Hh:Thorough S)
variable (hH:∀ i:Troupe (w.step V) (coming D.Z 105 5*radiusB x) (Words (w.step V)),Census S (fun z:ℂ=> ((Y z).1 i,(Y z).2 i)))
variable (i:Troupe (w.step V) (coming D.Z 105 5*radiusB x) (Words (w.step V)))(O: Aura (Scree.mid m B))
-- scalar/jet equality germs
include hH
variable (pL:∀ x:ℝ,(x:ℂ)∈ S→ Both (fun G=>SpiritEven p o G Ty) (Y x))
include Hh pL
local notation "ς"=> S
variable {z:ℂ}(t₀:z∈S)
include t₀
local notation "Jz"=> Y z

variable (a:∀ (i:Troupe (w.step V) (coming D.Z 105 5*radiusB x) (Words (w.step V)))(O:Aura (Scree.mid m B)),Film O ((Y z).1 i O) ∧ Film O ((Y z).2 i O))
include a
lemma targetSeedEven : SeedEven p (Y z).1 ∧ SeedEven p (Y z).2:=by
 suffices A: ∀ i O, Θ' i⊆ O.val→ TrefoilEven i O ((Y z).1 i O) p ∧ TrefoilEven i O ((Y z).2 i O) p from ⟨⟨fun i O t=> (A i O t).1⟩,⟨fun i O t=>(A i O t).2⟩⟩
 intro i O x; let W(V: Orbit ι)(v:ℂ):= erReads i O v Y V; let t(V): Form S (W V):=(hH i O V).form Hh.cover
 have forx (r:ℝ)(t:(r:ℂ)∈S): TrefoilEven i O ((Y r).1 i O) p ∧ TrefoilEven i O ((Y r).2 i O) p:=⟨(pL r t).1.seed.spruce i O x,(pL r t).2.seed.spruce i O x⟩
 let Q(V:Orbit ι)(g:Seat ι→SU.group.El):Orbit ι:= (Lattice.gauge g V.1,threadG g V.2); let T (g:Seat ι→ SU.group.El):= (hueV (tradew ι g)).restrictScalars ℝ
 have hg(V g): W (Q V g) z= (T g (W V z).1,T g (W V z).2):= Hh.compare (t _) ((t V).probe (T g)) (fun r l=>Prod.ext ((forx r l).1.theme.gaugeX V g) ((forx r l).2.theme.gaugeX V g)) t₀
 have hx(e:Θ' i= ∅)(V:Orbit ι)(A:Ids ι): W V z=W (V.1,A) z:= Hh.compare (t _) (t _) (fun r l=>Prod.ext ((forx r l).1.turf e V A) ((forx r l).2.turf e V A)) t₀
 have h0(V:Orbit ι)(p:∀ x:ℝ,(x:ℂ)∈ S→ W V x=0): W V z=0:= Hh.compare (t _) (form_const _ (0:Pair (Cipher ι))) p t₀
 have he(e:(Θ' i).Nonempty)(ht:¬ inspected (Θ' i) ⊆ O.val)(V:Orbit ι): W V z=0:=h0 V (fun x l=> Prod.ext (congrFun ((forx x l).1.readV e ht) V) (congrFun ((forx x l).2.readV e ht) V))
 have hl (V:Orbit ι)(v: ¬(Lattice.halo δ_ (Θ' i) ⊆ O.val ∧ Θ' i ⊆ flags p.threshold V.1)) : W V z=0:= h0 V (fun x l=>Prod.ext (not_not.mp fun h=>v ((forx x l).1.lives V h)) (not_not.mp fun h=>v ((forx x l).2.lives V h)))
 obtain ⟨K,Q⟩:=a i O; refine ⟨⟨⟨K.1,K.2,K.3,fun V g=>congrArg Prod.fst (hg V g)⟩,fun e v t=> congrArg Prod.fst (hx e v t),fun e k=>funext fun z=> congrArg Prod.fst (he e k z),fun v g=>not_not.mp fun u=>g (congrArg Prod.fst (hl v u))⟩,⟨⟨Q.1,Q.2,Q.3,fun V g=>congrArg Prod.snd (hg V g)⟩,fun e v t=> congrArg Prod.snd (hx e v t),fun e k=>funext fun z=> congrArg Prod.snd (he e k z),fun v g=>not_not.mp fun u=>g (congrArg Prod.snd (hl v u))⟩⟩
include pL a hH
private lemma saleEven0 : Both Sym_a (nixV (cone_f (Y z).1),nixV (cone_f (Y z).2)):=by
 let X(x:ℂ): Pair (Pax ι):=(nixV (cone_f (Y x).1),nixV (cone_f (Y x).2)); exact Thorough.muskGerm Hh t₀ X (fun i v=> veilX_chart hH Hh.cover i ∅ (Set.mem_univ _) v) (fun x h=>⟨(pL x h).1.musk,(pL x h).2.musk⟩)
private lemma saleEven1 : Both ZealQ (veilX Y z):=by
 exact Thorough.zealGerm Hh t₀ _ (veilX_chart hH Hh.cover) (fun x h=>⟨(pL x h).1.zeal,(pL x h).2.zeal⟩)
private lemma saleEven2 : Both Sym_a (veilG Y z):=by
 exact Thorough.muskGerm Hh t₀ _ (veilG_chart hH Hh.cover) (fun x h=>⟨(pL x h).1.oak,(pL x h).2.oak⟩)
private lemma saleEven3 : Both (fun x=> Sym_P (numbD x)) (veilP o Ty Y z):=by
 exact Thorough.numbGerm Hh t₀ _ (veilP_chart hH Hh.cover o Ty) (fun x h=>⟨(pL x h).1.numb,(pL x h).2.numb⟩)
set_option maxHeartbeats 1500000 in
private lemma pRealEven : SpiritEven p o (Y z).1 Ty:= by
 refine ⟨?_ ,?_,?_ ,?_ ,?_⟩
 · exact (targetSeedEven Ty Hh hH pL t₀ a).1
 · intro s i Vx; exact (saleEven0 Ty Hh hH pL t₀ a).1 s i Vx
 · intro s Vx u i Dv t l; exact (saleEven1 Ty Hh hH pL t₀ a).1 s Vx u i Dv t l
 · intro s i Vx; exact (saleEven2 Ty Hh hH pL t₀ a).1 s i Vx
 intro s; exact (saleEven3 Ty Hh hH pL t₀ a).1 s
set_option maxHeartbeats 1500000 in
private lemma pImEven : SpiritEven p o (Y z).2 Ty:= by
 refine ⟨?_ ,?_,?_ ,?_ ,?_⟩
 · exact (targetSeedEven Ty Hh hH pL t₀ a).2
 · intro s i Vx; exact (saleEven0 Ty Hh hH pL t₀ a).2 s i Vx
 · intro s Vx u i Dv t l; exact (saleEven1 Ty Hh hH pL t₀ a).2 s Vx u i Dv t l
 · intro s i Vx; exact (saleEven2 Ty Hh hH pL t₀ a).2 s i Vx
 intro s; exact (saleEven3 Ty Hh hH pL t₀ a).2 s
lemma inheritingEven: Both (fun x=>SpiritEven p o x Ty) (Y z):= ⟨pRealEven Ty Hh hH pL t₀ a,pImEven Ty Hh hH pL t₀ a⟩
end
end Focus
end Pitching
end YM.CF.Py.Rate
