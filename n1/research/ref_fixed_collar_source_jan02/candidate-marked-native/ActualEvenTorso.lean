import ActualEvenLantern
import ActualEvenVapor
import YM.CF.Vp929.Kinematic.Torso
import YM.CF.Vp929.Kinematic.Vise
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
local notation "y"=> Scales.y SU.group R.L x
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
namespace Lid
variable (H: Lid o p p' f)
variable {F F': Corr (Scree.mid n B)}
local notation "τ"=> radiusB x
variable (Mk: Monk SU.group (w.step V))(A₀:Ids (Scree.mid m B))(T₁:Ids (Scree.mid n B))
local notation "Rc" v:max=> poleY Mk v (Scales.y SU.group R.L x)
local notation "Δ" => (o.muster.post+90)*radiusB x
local notation "Δ₀"=> (D.pilot.hat R x)
local notation "χ"=> (shotM o.muster.vita)

variable {N0:ℕ}(Req:w.Request V U W J q N0 x p p')
variable (hF:Location.grossEven (h:=h) p' f F)
local notation "BE" β:max F:max=> baseEven (q:=q) (J:=J) (w:=w) p' β F
variable {X X':Pilot}
local notation "θ"=> (vast (k:=D.Z.N1*τ) A')
local notation "Μ"=> Cipher ι
local notation "Λ" z:max l:max=> (lanternEven H Req Mk A₀ T₁ z l hF)
local notation "Tt"=> o.muster.trot
local notation "Tr"=> o.muster.room
local notation "Tx"=> o.muster.post
local notation "δ"=> Jq Tt Tr Tx
private abbrev opQEven (β:ℝ) (F:Corr η) (i:Rust η):= OpK S' x (Ys β F) (Rc β) T₁ (w.Φ (V:=V)) Tt Tr Tx i
include H
private lemma guard_t_even (i:Support (More η))(hb:β∈Year R x)(hb':β'∈Year R x): guardB S' x (Ys β F) (Rc β) Jq Tt Tr Tx i=guardB S' x (Ys β' F') (Rc β') Jq Tt Tr Tx i:= by
 unfold guardB; rw [show (poleY Mk β y).sent x Jq Tt Tr Tx (Ys β F).beta= (poleY Mk β' y).sent x Jq Tt Tr Tx (Ys β' F').beta from ((spirit_X o.muster Mk H.night (H.pos hb)).2.trans (spirit_X o.muster Mk H.night (H.pos hb')).2.symm)]; rfl
private lemma op_eq_even (hb:β∈Year R x)(i:Rust η)(F:Corr η): opQEven (o:=o) (p':=p') Mk T₁ y F i= opQEven (o:=o) (p':=p') Mk T₁ β F i:= by
 have Q(L:Lattice.Support (Domain n B)): guardB S' x (Ys y F) (Rc y) Jq Tt Tr Tx L=guardB S' x (Ys β F) (Rc β) Jq Tt Tr Tx L:= guard_t_even (p':=p') H Mk L H.living hb
 have U: (poleY Mk y y).sent x Jq Tt Tr Tx y= (poleY Mk β y).sent x Jq Tt Tr Tx β:= (spirit_X o.muster Mk H.night H.night).2.trans (spirit_X o.muster Mk H.night (H.pos hb)).2.symm
 unfold opQEven OpK; cases i with
 | inl i=>  dsimp only [Sum.elim_inl, sheer]; rw [Q i.1.val.2,U]; rfl
 | inr i=> dsimp only [Sum.elim_inr,shineK]; rw [Q _,U]; rfl
variable (t:Troupe (w.step V) (coming D.Z 105 5*radiusB x) (Words (w.step V)))
local notation "B0"=> (penn S' t)
local notation "Hk" z:max l:max=> (Λ z l).stageT x Tx t

section
variable (z l:ℂ)(p0:Ride S')
lemma torsoEven (hb:β∈Year R x)(hv:fends p p' o β X)(Lx:BE β F):
    let U:=groupTideEven Mk A₀ T₁ X hv Lx
    (Hk z l).knots p0=(U.stageT x Tx t).knots p0 ∧
      (Hk z l).voice=(U.stageT x Tx t).voice ∧
      (Hk z l).rhythm p0=(U.stageT x Tx t).rhythm p0:=by
  intro U
  let L0:=H.choice hb (F:=0) (Location.gross_zero p' D _ H.start)
  have Q(Rt:Stores S'):(Λ z l).blocks Rt=U.blocks Rt:=by
    rw [evenBlocksZero,show U.blocks Rt=(groupTide Mk A₀ T₁ X hv L0).blocks Rt from
      evenGroupBlocksZero Mk A₀ T₁ X hv Lx L0 Rt]
    exact (H.qori Mk A₀ T₁ H.living hb (H.crew y H.living).1 hv H.still L0 Rt).2
  refine ⟨?_,?_,?_⟩
  · change (Λ z l).heatT t p0=U.heatT t p0
    unfold Eire.EvenSource.EvenDress.heatT Eire.EvenSource.EvenDress.coats
    rw [Q]
    rfl
  · let t0:=penn S' t
    let f(β):=opQEven (o:=o) (p':=p') (Eire.trot S' Mk t0) T₁ β F
    have e:(Λ z l).bodyL x Tx t=U.bodyL x Tx t:=
      prod_congr (s₁:=t.toRight.toLeft) (f:=f y) (g:=f β) rfl
       (fun i _=>H.op_eq_even (Eire.trot S' Mk t0) T₁ hb i F)
    exact congrArg Subtype.val e
  · let f(Pq:Rill.Arch w.G d):=Eire.paint S' (20*τ) o.bags o.SheepR.dyes
      Pq.val.1.1 Pq.val.2 T₁ t.toLeft (Plume.walksK T₁)
    exact congrArg f (Q (penn S' t))
end

lemma tenorEven (hb:β∈Year R x)(hv:fends p p' o β X)(Lx:BE β F)
    (g:X.cost=D.pilot.cost)(v:X.s=D.pilot.s):
    Hk (β:ℂ) (χ (X.hat R x) β:ℂ)=(groupTideEven Mk A₀ T₁ X hv Lx).stageT x Tx t:=by
  let l:ℂ:=χ (X.hat R x) β
  let Lz:=Λ (β:ℂ) l
  let Ω:=groupTideEven Mk A₀ T₁ X hv Lx
  let L0:=H.choice hb (F:=0) (Location.gross_zero p' D _ H.start)
  have Dp:Lz.brew t=Ω.brew t:=by
    unfold Eire.EvenSource.EvenDress.brew
    dsimp only
    refine congrArg₂ (·*·) (prod_congr rfl fun i hi=>?_) (prod_congr rfl fun i hi=>?_)
    · rw [show Ω.rare B0 i=(groupTide Mk A₀ T₁ X hv L0).rare B0 i from
        evenGroupRareZero Mk A₀ T₁ X hv Lx L0 _ _]
      exact (H.jewelReal Mk A₀ T₁ B0 i g v hb hv L0).symm
    · rw [show Ω.coin B0 i=(groupTide Mk A₀ T₁ X hv L0).coin B0 i from
        evenGroupCoinZero Mk A₀ T₁ X hv Lx L0 _ _]
      exact (H.crownReal Mk A₀ T₁ B0 i g v hb hv L0).symm
  have h:=fun p=>torsoEven H Req Mk A₀ T₁ hF t (β:ℂ) l p hb hv Lx
  have code:∀ (U V:ModeW (Eire.mint S') Eire.rayB (BranchX S' θ Δ) t),
      U.knots=V.knots→U.voice=V.voice→U.rhythm=V.rhythm→U.diet=V.diet→U=V:=by
    intro U V P Q R F;cases U;cases V;congr
  exact code _ _ (funext fun i=>(h i).1) (h ⊥).2.1
    (funext fun i=>(h i).2.2) (funext fun i=>congrArg Subtype.val Dp)

lemma blazon_on_even (P0:Ride S')(hb:β∈Year R x)(hv:fends p p' o β X)
    (Lx:BE β F)(g:X.cost=D.pilot.cost)(v:X.s=D.pilot.s):
    (Λ (β:ℂ) (χ (X.hat R x) β:ℂ)).blazon x Tx t P0=
      (groupTideEven Mk A₀ T₁ X hv Lx).blazon x Tx t P0:=by
  change (if capG S' (flags (temp x) Mk.V) (chillB Mk) p'.threshold t P0 then
      Scion.vigor (Hk (β:ℂ) (χ (X.hat R x) β:ℂ)) P0 else 0)=_
  rw [Eire.EvenSource.EvenDress.blazon,tenorEven H Req Mk A₀ T₁ hF t hb hv Lx g v]
  rfl

lemma brew_quanta_even (z l:ℂ):
    (Λ z l).brew t=l⁻¹^(quanta (x:=x) Mk t) • (Λ z 1).brew t:=by
  unfold Eire.EvenSource.EvenDress.brew
  dsimp only
  let Jx(j:Hos S' z'):=Fintype.card (Frozen j.val x Mk.park)
  let Yx:=penn S' t
  let B'(i:Hos S' z'):=H.jewel Mk A₀ T₁ Yx i z
  let Fq:=∏ j∈t.toRight.toRight,H.crown Mk A₀ T₁ Yx j z
  change (∏ i∈liftK S' t.toLeft,(l⁻¹^(Jx i)) • B' i)*Fq=
    l⁻¹^(quanta (x:=x) Mk t) •
       ((∏ i∈liftK S' t.toLeft,((1:ℂ)⁻¹^(Jx i)) • B' i)*Fq)
  simp only [inv_one,one_pow,one_smul]
  rw [Finset.prod_smul,Finset.prod_pow_eq_pow_sum,Algebra.smul_mul_assoc]
  rfl

lemma blazon_quanta_even(z l:ℂ)(S0:Ride S'):
    (Λ z l).blazon x Tx t S0=
      l⁻¹^(quanta (x:=x) Mk t) • (Λ z 1).blazon x Tx t S0:=by
  let D:=l⁻¹^(quanta (x:=x) Mk t)
  let U(a):=(Λ z a).stageT x Tx t
  have hg:vig (U l)=D • vig (U 1):=by
    ext1 i;apply Subtype.ext
    unfold vig
    change tempo (U l) i=_ • tempo (U 1) i
    unfold Scion.tempo
    split
    · change issue ((U 1).knots i) (U 1).voice ((U 1).rhythm i) *
        ((Λ z l).brew t).val=_
      rw [brew_quanta_even H Req Mk A₀ T₁ hF t z l]
      exact Algebra.mul_smul_comm ..
    rw [smul_zero]
  change (if capG S' (flags (temp x) Mk.V) (chillB Mk) p'.threshold t S0
    then Scion.vigor (U l) S0 else 0)=
      D • (if capG S' (flags (temp x) Mk.V) (chillB Mk) p'.threshold t S0
      then Scion.vigor (U 1) S0 else 0)
  split
  · change reconL.symm (vig (U l)) S0=_
    rw [hg,Mew.recon_smul]
    rfl
  rw [smul_zero]
end Lid
end Pitching
end YM.CF.Py.Rate
