import ActualEvenCellar
import YM.CF.Vp929.Kinematic.Murmur
import YM.CF.Vp929.Kinematic.Token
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
namespace Cellar
variable {N0:ℕ} (Z:Cellar N0 o p p' c f ag Cg)
open Lilt Lid Plume.Rate
variable {X:Pilot}{F:Corr (Scree.mid n B)}
variable (t:Troupe (w.step V) (coming D.Z 105 5*radiusB x) (Words (w.step V)))(P0:Ride (w.step V))
local notation "ρ₁"=> D.pilot.hat R x
local notation "ιw"=> ρ₁/2
local notation "M'"=> Stilo.bay P0
local notation "FV"=> (cook S' t.toLeft).flags
local notation "Φ₀"=> Rue.litres p.threshold (Stilo.bay P0) (cook S' t.toLeft).flags
local notation "Ω"=> Cord S'
local notation "Λ"=> (quanta (x:=x))
local notation "H"=> Z.toLid
local notation "χ"=> shotM o.muster.vita
local notation "Υ" X:max v:max=> (χ (Pilot.hat X R x) v:ℂ)
local notation "μ"=> Cipher ι

variable (hF:Location.grossEven (h:=h) p' f F)
variable {E:Type}[MeasurableSpace E]
variable {z l:ℂ}{S_:Cord S'}
local notation "BE" β:max F:max=>baseEven (q:=q) (J:=J) (w:=w) p' β F
local notation "δs" hb:max=>Z.peer hb

lemma pulseEven (S_:Ω)(i:Orbit ι)(z l:ℂ):
    Z.patternEven t P0 hF z l i S_=
      l⁻¹^(tokenFuel t S_) • Z.patternEven t P0 hF z 1 i S_ :=
  Lid.blazon_quanta_even Z.toLid (cort i.1 S_) i.2 S_.2.2 Z.request hF t z l P0

lemma taleEven_entire (a:Orbit ι)(S_:Ω):Differentiable ℂ
    (fun z:ℂ=>Z.patternEven t P0 hF z 1 a S_):=
  Lid.blazon_entire_even Z.toLid (cort a.1 S_) a.2 S_.2.2 Z.request t hF P0

lemma matchEvenReal (S_:Ω)(i:Orbit ι)(hb:β∈Year R x)
    (hv:fends p p' o β X)(Lx:BE β F)(g:X.cost=D.pilot.cost)(v:X.s=D.pilot.s):
    Z.patternEven t P0 hF (β:ℂ) (Υ X β) i S_=
      regionEven t P0 f hv Lx i (δs hb S_):=
  Lid.blazon_on_even Z.toLid (cort i.1 S_) i.2 S_.2.2 Z.request hF t P0 hb hv Lx g v

lemma patternMasterEven(S_:Ω)(i:Orbit ι)(hb:β∈Year R x)(Lx:BE β F):
    Z.patternEven t P0 hF (β:ℂ) 1 i S_=
      (Υ P' β)^(tokenFuel t S_) • regionEven t P0 f (H.crew β hb).1 Lx i (δs hb S_):=by
  rw [←matchEvenReal Z t P0 hF S_ i hb (H.crew β hb).1 Lx rfl rfl,
    pulseEven Z t P0 hF S_ i _ (Υ P' β),smul_smul,inv_pow,mul_inv_cancel₀,one_smul]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (H.shot_p hb P' (H.crew β hb).1).ne')

abbrev tinyEven (hb:β∈Year R x) :=
  regionEven t P0 f (H.fend hb (H.scaler hb)) (H.choiceEven Z.request hb hF)
abbrev grandEven (hb:β∈Year R x) :=
  regionEven t P0 f (H.crew β hb).1 (H.choiceEven Z.request hb hF)
lemma patternRealEven (S_:Ω)(i:Orbit ι)(hb:β∈Year R x):
    Z.patternEven t P0 hF (β:ℂ) (latticeFieldEstimatesB o β) i S_=
      Z.tinyEven t P0 hF hb i (δs hb S_) := by
  rw [H.latticeFieldEstimates_real hb]
  exact matchEvenReal Z t P0 hF S_ i hb (H.fend hb (H.scaler hb))
    (H.choiceEven Z.request hb hF) rfl rfl
lemma ratioMasterEven (S_:Ω)(i:Orbit ι)(hb:β∈Year R x)(hv:fends p p' o β X)
    (ga:X.cost=D.pilot.cost)(gs:X.s=D.pilot.s):
    regionEven t P0 f hv (H.choiceEven Z.request hb hF) i S_=
      ((Υ P' β)/(Υ X β))^(tokenFuel t S_) • Z.grandEven t P0 hF hb i S_ := by
  let S0:=(δs hb).symm S_
  let l:=Υ P' β; let l':=Υ X β
  let k:=tokenFuel t S_
  have hh:tokenFuel t S0=k:=rfl
  have h0:=matchEvenReal Z t P0 hF S0 i hb hv (H.choiceEven Z.request hb hF) ga gs
  rw [show (δs hb) S0=S_ from MeasurableEquiv.apply_symm_apply _ _] at h0
  calc
    _=Z.patternEven t P0 hF β l' i S0:=h0.symm
    _=l'⁻¹^k • Z.patternEven t P0 hF β 1 i S0:=by
      simpa only [hh] using pulseEven Z t P0 hF S0 i _ l'
    _=l'⁻¹^k • (l^k • Z.grandEven t P0 hF hb i S_):=by
      rw [patternMasterEven Z t P0 hF S0 i hb (H.choiceEven Z.request hb hF),hh,
        show (δs hb) S0=S_ from MeasurableEquiv.apply_symm_apply _ _]
      rfl
    _=(l/l')^k • Z.grandEven t P0 hF hb i S_:=by
      rw [div_pow,div_eq_mul_inv,inv_pow,smul_smul,mul_comm (l'⁻¹^k)]


lemma atTextEven (he:Fairy S' ιw S_)(a:Orbit ι):
    Z.patternEven t P0 hF z l a (yearT S_ M')=Z.patternEven t P0 hF z l a S_:=by
  have T:=taleEven_entire Z t P0 hF a
  rw [pulseEven Z t P0 hF (yearT S_ M') a z l,pulseEven Z t P0 hF S_ a z l]
  change l⁻¹^(tokenFuel t S_) • _=_
  apply congrArg (l⁻¹^(tokenFuel t S_) •·)
  refine congrFun (axis_eq (x:=y) (T _) (T _) ?_) z
  filter_upwards [H.day] with β hb
  simp_rw [fun S_=>patternMasterEven Z t P0 hF S_ a hb (H.choiceEven Z.request hb hF)]
  rw [←Z.peer_reset _ _ hb,resetEvenReal Z t P0 hb (H.crew β hb).1
    _ Z.master_pond _ (peer_master Z hb he) a]
  rfl

lemma atLitreEven(he:Fairy S' ιw S_)(a b:Orbit ι)(pa:a.1∈Φ₀)(pb:b.1∈Φ₀)
    (hv:Agrees M' a.1 b.1)(g:Set.EqOn a.2 b.2 M')(x₀:FV⊆M'):
    Z.patternEven t P0 hF z l a S_=Z.patternEven t P0 hF z l b S_:=by
  rw [pulseEven Z t P0 hF S_ a z l,pulseEven Z t P0 hF S_ b z l]
  apply congrArg (l⁻¹^(tokenFuel t S_) •·)
  refine congrFun (axis_eq (x:=y) (taleEven_entire Z t P0 hF a S_)
    (taleEven_entire Z t P0 hF b S_) ?_) z
  filter_upwards [H.day] with β hb
  simp_rw [fun i=>patternMasterEven Z t P0 hF S_ i hb (H.choiceEven Z.request hb hF)]
  exact congrArg _ (songEvenReal Z t P0 hb (H.crew β hb).1 _ Z.master_pond _
    (peer_master Z hb he) a b pa pb hv g x₀)

lemma fuelEven_m:Measurable (tokenFuel t):=by
  let f(v:Arena.Tab S'):=∑ j∈liftK S' t.toLeft,Fintype.card (Frozen j.val x v.1)
  exact (measurable_of_countable f).comp measurable_fst

lemma patternEven_m(a:E→Orbit ι)(q:Measurable a)(g:E→Ω)(hv:Measurable g)
    (he:∀ x,Fairy S' ιw (g x)):
    Measurable (fun x=>Z.patternEven t P0 hF z l (a x) (g x)):=by
  have ha:StronglyMeasurable (fun x=>Z.patternEven t P0 hF z 1 (a x) (g x)):=by
    apply strong_axis (s:=Set.Ioo (y/2) (2*y))
      (fun i=>taleEven_entire Z t P0 hF (a i) (g i)) isOpen_Ioo
      (Set.nonempty_Ioo.mpr (by linarith [H.park]))
    intro β hb
    have hx:β∈Year R x:=Set.Ioo_subset_Icc_self hb
    simp_rw [fun u v=>patternMasterEven Z t P0 hF v u hx (H.choiceEven Z.request hx hF)]
    apply Measurable.stronglyMeasurable
    exact Measurable.smul ((show Measurable (fun _:E=>Υ P' β) from measurable_const).pow
      ((fuelEven_m (t:=t)).comp hv))
      (allEvenReal_m Z t P0 hx (H.crew β hx).1 _ (fun i=>⟨δs hx (g i),peer_master Z hx (he i)⟩)
        (Measurable.subtype_mk ((δs hx).measurable.comp hv)) a q)
  simp_rw [fun u v=>pulseEven Z t P0 hF v u z l]
  exact Measurable.smul ((show Measurable (fun _:E=>l⁻¹) from measurable_const).pow
    ((fuelEven_m (t:=t)).comp hv)) ha.measurable


lemma emptyEvenTill(x₀:¬FV⊆M')(a:Orbit ι)(S_:Ω):Z.patternEven t P0 hF z l a S_=0:=by
  unfold patternEven Eire.EvenSource.EvenDress.blazon
  split
  · rename_i h
    exact False.elim (x₀ (h.2.2 ▸ Finset.inter_subset_right))
  rfl
lemma shapeEvenPattern(a:Orbit ι)(S_:Ω):
    Flour (camp M') (Z.patternEven t P0 hF z l a S_).val:=by
  unfold patternEven Eire.EvenSource.EvenDress.blazon
  split
  · exact Scion.grill ..
  exact Flour.trivial
lemma fumeEven_m(z:ℂ):Measurable (uncurry (Z.fumeEven t P0 hF z)):=
  measurable_prefix P0 _ (patternEven_m Z t P0 hF measurable_fst _
    (measurable_subtype_coe.comp measurable_snd) (fun i=>i.2.prop))

lemma fumeEven_fairy(z:ℂ)(S_:Ω)(a:Orbit ι)(he:Fairy S' ιw S_):
    Z.fumeEven t P0 hF z a S_=
      Z.patternEven t P0 hF z (latticeFieldEstimatesB o z) a S_:=
  root_prefix _ _ (H.park.le) (fun _ a h=>atTextEven Z t P0 hF h a) S_ he a

lemma precipRealEven (hb:β∈ Year R x)(a:Orbit ι): Z.precipEven t P0 hF β a= ∫ i,Z.tinyEven t P0 hF hb a i∂ Z.epoch hb:= by
 let u:=Z.peer hb; let v:=Cay.rune β y; let g(i):=Z.tinyEven t P0 hF hb a i; let f:= Z.fumeEven t P0 hF (β:ℂ)
 unfold precipEven; rw [comp_apply,←Complex.ofReal_div,←Cay.rune_s (Z.toLid.pos hb) Z.toLid.night, pour_real _ (Z.toLid.scaling_p hb) Z.toLid.park (Z.fumeEven t P0 hF (β:ℂ) a) (((Z.fumeEven_m t P0 hF (β:ℂ)).comp ((show Measurable (fun _:Ω=>a) from measurable_const).prodMk measurable_id)).stronglyMeasurable) (fun i=>(pay_prefix ..).symm)]
 change _=∫ i,g i∂ Z.epoch hb; rw [← (Z.epoch_move hb).symm.integral_comp' g]; exact integral_congr_ae ((posed_ae (S:=S') (Z.toLid.scaling_p hb) Z.toLid.park).mono fun i p=> (fumeEven_fairy Z t P0 hF _ i _ p).trans (Z.patternRealEven t P0 hF i a hb))
end Cellar
end Pitching
end YM.CF.Py.Rate
