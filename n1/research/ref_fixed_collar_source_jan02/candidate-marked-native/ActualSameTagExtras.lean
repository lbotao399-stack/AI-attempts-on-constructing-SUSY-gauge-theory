import ActualEvenDirectCoordinate
import ActualSameTagLunar
import YM.CF.Vp929.Pre.Extras
import YM.CF.Vp929.Pre.Livery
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
local notation "A0"=> (Z.toLid.choice Q (gross_shape hF (le_refl f)))
variable {Lz:Troupe (w.step V) (coming D.Z 105 5*radiusB x) (Words (w.step V))→ Aura (Scree.mid m B)→ Orbit (Scree.mid m B)→Cipher (Scree.mid m B)}{Cp:Troupe (w.step V) (coming D.Z 105 5*radiusB x) (Words (w.step V))→ Aura (Scree.mid m B)→ Raid (Scree.Dwell (Scree.mid m B))}
namespace LunarSame
open YM.CF.Py.SameTag
open Prism Vow YM.CF.Py.Rate.Pitching.Focus.Lunar
variable (Vq:Rill.Arch w.G d) (tag:Bool) (u0:Ket SU.Aux)
local notation "A₂"=> Scree.Hub η → Cipher η
local notation "LΛ"=> Youth m n B→ InkD ι
local notation "RΛ"=> Roc η
local notation "Ξm"=> Youth m n B
local notation "S0"=> sunSame (p:=p) (p':=p') Vq tag u0 o
local notation "RP"=> rope_i (H:=oWell)
local notation "Xi0"=> keep_A (H:=oWell)
private abbrev solar (F:LΛ) := sunY (RP) Xi0 (fun p:(Roc (Scree.mid n B)× Aura (Scree.mid m B))=> ∑ i:Ξm with i.1=p.1 ∧ i.2.1=p.2,F i)
private abbrev sunrise (F:LΛ) := sunY univ (EpR (N:=mid m B) x) (fun t=> ∑ i:Ξm with lift_I i=t,F i)
/- Additional regular (after writ) & mark. They are truly linear. -/
abbrev radix (A:A₂) : RegBudget ι:= writP (sunrise (x:=x) (S0 A) - solar (o:=o) (S0 A))
abbrev gyre (L:LΛ) : Cusp (Scree.mid m B):= soot_T univ ref_A (ref_B x) (ref_Q x) (oV ∘ L)
abbrev rose(A:A₂) : Cusp ι:= writY (gyre (x:=x) (S0 A))
local notation "fx"x:max=> radix (p:=p) (p':=p') (o:=o) Vq tag u0 x
local notation "gx"x:max=> rose (p:=p) (p':=p') (o:=o) Vq tag u0 x
private lemma sunrise_sub (F G:LΛ): sunrise (x:=x) (F-G) = sunrise (x:=x) F-sunrise (x:=x) G:=by funext i; unfold sunrise sunY; simp only [Pi.sub_apply,sum_sub_distrib]
private lemma solar_sub (F G:LΛ): solar (o:=o) (F-G)= solar (o:=o) F-solar (o:=o) G:=by funext i; unfold solar sunY; simp only [Pi.sub_apply,sum_sub_distrib]
lemma radix_sub (A B:A₂) :fx (A-B)=fx A - fx B:=by unfold radix; rw [sunSame_sub,sunrise_sub,solar_sub]; simp_rw [map_sub]; abel
lemma radix_smul (A:A₂)(t:ℝ) : fx (t • A)= t • fx A:=by
 have ht(F:LΛ): sunrise (x:=x) (t • F)= t • sunrise (x:=x) F:=by unfold sunrise sunY; funext w; simp only [Pi.smul_apply,smul_sum]
 have hu(F:LΛ): solar (o:=o) (t • F)= t • solar (o:=o) F:=by unfold solar sunY; funext w; simp only [Pi.smul_apply,smul_sum]
 unfold radix; rw [←Complex.coe_smul t A,sunSame_scale,Complex.coe_smul,ht,hu,←smul_sub,map_smul]
private lemma spanned (k:Aura ι)(x:Support (More ι))(p q:Copy ι): Vow.flick k (p-q) x= Vow.flick k p x-Vow.flick k q x:= by unfold Vow.flick; split; rfl; exact (sub_self _).symm
lemma rose_sub (A B:A₂): gx (A-B)=gx A - gx B:=by
 have hh(A B:LΛ): gyre (x:=x) (A-B)= gyre (x:=x) A- gyre (x:=x) B:=by
    unfold gyre soot_T; rw [←sum_sub_distrib]; refine sum_congr rfl fun i _=>?_ ; funext j T; unfold stroke chasmR; by_cases he:j=ref_Q x i; · subst j; simp only [Pi.sub_apply,Pi.single_eq_same,Function.comp_apply]; rw [show oV (A i-B i)=oV (A i)-oV (B i) from rfl,spanned,spanned]; abel
    simp_rw [Pi.sub_apply,Pi.single_eq_of_ne he, Pi.zero_apply,sub_self]
 unfold rose; rw [sunSame_sub,hh,map_sub]
lemma rose_smul (A:A₂)(t:ℝ): gx (t•A)= t • gx A:=by
 have heS(k:Aura ι)(x:Support (More ι))(p: Copy ι):Vow.flick k (t•p) x=t • Vow.flick k p x:=by unfold Vow.flick; split; rfl; exact (smul_zero _).symm
 have hh(A:LΛ):gyre (x:=x) (t • A)= t • gyre (x:=x) A:=by
    unfold gyre soot_T; rw [smul_sum]; apply sum_congr rfl; intro i _; funext j T; unfold stroke chasmR; by_cases he:j=ref_Q x i; · subst j; simp only [Pi.smul_apply,Pi.single_eq_same,Function.comp_apply]; rw [show oV (t • A i)= t • oV (A i) from rfl,heS,heS]; exact Eq.symm (smul_sub ..)
    simp_rw [Pi.smul_apply,Pi.single_eq_of_ne he, Pi.zero_apply,smul_zero]
 unfold rose; rw [←Complex.coe_smul t A,sunSame_scale,Complex.coe_smul,hh,map_smul]

lemma radix_zero: fx 0=0:= by simpa using radix_smul (p:=p) (p':=p') (o:=o) Vq tag u0 0 0
lemma rose_zero : gx 0=0:=by simpa using rose_smul (p:=p) (p':=p') (o:=o) Vq tag u0 0 0
abbrev radixLin : A₂ →ₗ[ℝ] RegBudget ι := {
 toFun:= fun x=> fx x
 map_add':= fun a b=>(sub_eq_iff_eq_add').1 ((radix_sub Vq tag u0 (a+b) a).symm.trans (show fx (a+b-a)= fx b by rw [add_sub_cancel_left]))
 map_smul':= fun t X=> radix_smul Vq tag u0 X t }
abbrev roseLin : A₂ →ₗ[ℝ] Cusp ι:={
 toFun := fun x=> gx x
 map_add':= fun a b=>(sub_eq_iff_eq_add').1 ((rose_sub Vq tag u0 (a+b) a).symm.trans (show gx (a+b-a)=gx b by rw [add_sub_cancel_left]))
 map_smul':= fun t X=> rose_smul Vq tag u0 X t }


/-- Exact full noncash linear maps: unchanged mixed route and both
equal-tag ordered corrections, with the same placement and owner maps. -/
abbrev radixLinEven: A₂ →ₗ[ℝ] RegBudget ι :=
  Lunar.radixLin (p:=p) (p':=p') (o:=o) Vq +
    radixLin (p:=p) (p':=p') (o:=o) Vq false u0 +
    radixLin (p:=p) (p':=p') (o:=o) Vq true u0
abbrev roseLinEven: A₂ →ₗ[ℝ] Cusp ι :=
  Lunar.roseLin (p:=p) (p':=p') (o:=o) Vq +
    roseLin (p:=p) (p':=p') (o:=o) Vq false u0 +
    roseLin (p:=p) (p':=p') (o:=o) Vq true u0

/-- One exact same-tag deterministic coordinate, not just the globally
compensated action. The two tags are subsequently added once each. -/
lemma same_turnExact (Fv:LΛ)
    (hFv:∀ t:Ξm,∀ V':Pane ι,(Fv t V').val=
      carsSame u0 tag t.2.2.1 t.2.2.2 V'
        (glaspSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
          V o.SheepR D.D Vq C' D.X D.jp tag t)):
    writ_E (EdvSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
      V o.SheepR D.D Vq C' D.X D.jp tag Fv
       - actualSolarSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
          V o.SheepR D.D Vq C' D.X D.jp (fun _=>Fv) tag)
      = radixLin (p:=p) (p':=p') (o:=o) Vq tag u0 (Lunar.pennies F.1)
    ∧ writ_K (soot_T (forgeSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
        V o.SheepR D.D Vq C' D.X D.jp tag)
        ref_A (ref_B x) (ref_Q x) (oV ∘ Fv))
      =roseLin (p:=p) (p':=p') (o:=o) Vq tag u0 (Lunar.pennies F.1):=by
  let G:= S0 (Lunar.pennies F.1)
  have hG:Fv=G:=by
    funext i V'
    apply Subtype.ext
    rw [hFv,birthSame]
  subst Fv
  let L:=forgeSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
      V o.SheepR D.D Vq C' D.X D.jp tag
  have hz(t:Ξm)(ht:t∉L):G t=0:=by
    funext V'
    apply Subtype.ext
    rw [hFv]
    exact anchorSame (H:=Up β) V o.SheepR D.D Vq C' D.X D.jp tag u0 t ht V'
  have hm(e:Ξm→Prop)[DecidablePred e]:
      (∑ i∈L with e i,G i)=∑ i with e i,G i:=
    sum_subset (filter_subset_filter _ (subset_univ _))
      (fun i v q=>hz i (fun t=>q (mem_filter.mpr ⟨t,(mem_filter.mp v).2⟩)))
  constructor
  · have h1:EdvSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
        V o.SheepR D.D Vq C' D.X D.jp tag G=sunrise (x:=x) G:=by
      unfold EdvSame sunrise sunY traySame
      simp_rw [hm]
    have h2:actualSolarSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
        V o.SheepR D.D Vq C' D.X D.jp (fun _=>G) tag=solar (o:=o) G:=by
      unfold actualSolarSame solar sunY carSame ropeEven rope_i
      simp_rw [hm]
    rw [h1,h2]
    rfl
  · change writ_K _=writ_K (gyre (x:=x) G)
    congr 1
    apply sum_subset (subset_univ _)
    intro i h hi
    simp_rw [Function.comp_apply,hz i hi]
    have h0(X:Aura ι):Vow.flick X (oV (0:Pane ι→Cipher ι))=fun _=>0:=by
      funext j
      unfold Vow.flick
      split <;> rfl
    unfold stroke chasmR
    rw [h0,h0]
    simp


/-- The mixed contribution uses exactly the original Lunar.turn_L.
Only the one Placement is assigned here; both equal-side corrections
are separate signed differences, not additional placements. -/
lemma mixed_turnExact (Fm:LΛ)
    (hm:∀ t:Ξm,∀ V':Pane ι,(Fm t V').val=
      cars_P t.2.2.1 t.2.2.2 V'
        (glasp (H:=Up β) (X:=Xs β) (Y:=Ys β F)
          V o.SheepR D.D Vq C' D.X D.jp t)):
    writ_E (Placement o Ty Lz+
      (EdvP (H:=Up β) (X:=Xs β) (Y:=Ys β F)
        V o.SheepR D.D Vq C' D.X D.jp Fm-
        actualSolarMixed (H:=Up β) (X:=Xs β) (Y:=Ys β F)
          V o.SheepR D.D Vq C' D.X D.jp Fm))
      = writ_E (Placement o Ty Lz)+
        Lunar.radixLin (p:=p) (p':=p') (o:=o) Vq (Lunar.pennies F.1)
    ∧ writ_K (soot_T (forge_P (H:=Up β) (X:=Xs β) (Y:=Ys β F)
        V o.SheepR D.D Vq C' D.X D.jp)
        ref_A (ref_B x) (ref_Q x) (oV ∘ Fm))
      =Lunar.roseLin (p:=p) (p':=p') (o:=o) Vq (Lunar.pennies F.1):=by
  let E:RegBudget ι:=sunY (rope_i (H:=Up β)) (keep_A (H:=Up β))
       (Eρ (H:=Up β) (Uφ:=Lz) V o.SheepR D.D Vq C' D.X D.jp Ty Fm)
       +EdvP (H:=Up β) (X:=Xs β) (Y:=Ys β F) V o.SheepR D.D Vq C' D.X D.jp Fm
  let K:Cusp ι:=soot_T (forge_P (H:=Up β) (X:=Xs β) (Y:=Ys β F)
      V o.SheepR D.D Vq C' D.X D.jp) ref_A (ref_B x) (ref_Q x) (oV ∘ Fm)
  have h:E=Placement o Ty Lz+
      (EdvP (H:=Up β) (X:=Xs β) (Y:=Ys β F)
        V o.SheepR D.D Vq C' D.X D.jp Fm-
        actualSolarMixed (H:=Up β) (X:=Xs β) (Y:=Ys β F)
          V o.SheepR D.D Vq C' D.X D.jp Fm):=by
    funext i W
    unfold E Placement actualSolarMixed sunY Eρ ropeEven rope_i
    simp only [Pi.sub_apply,Pi.add_apply,Finset.sum_apply,Finset.sum_sub_distrib]
    abel
  have hL:YM.CF.Py.Lunar (H:=Up β) (Uφ:=Lz) (Y:=Ys β F) (X:=Xs β)
      V o.SheepR D.D Vq C' D.X D.jp Ty E K:=⟨⟨Fm,hm,rfl,rfl⟩⟩
  rw [←h]
  exact Lunar.turn_L Ty Vq E K hL


/-- Complete coordinate equality on the same real native chart.
hR is the actual full_regular_coordinate, with the definitional
rope_i=ropeEven placement. hK comes from the exact owner fields,
not their compensated fuelV equality. -/
lemma turnEvenExact (E:RegBudget ι)(K:Cusp ι)
    (Fm:LΛ)(Fs:Bool→LΛ)
    (hm:∀ t:Ξm,∀ W:Pane ι,(Fm t W).val=
      cars_P t.2.2.1 t.2.2.2 W (glasp (H:=Up β) (X:=Xs β) (Y:=Ys β F)
        V o.SheepR D.D Vq C' D.X D.jp t))
    (hs:∀ b t W,(Fs b t W).val=carsSame u0 b t.2.2.1 t.2.2.2 W
      (glaspSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
        V o.SheepR D.D Vq C' D.X D.jp b t))
    (hR:E=Placement o Ty Lz+
      (EdvP (H:=Up β) (X:=Xs β) (Y:=Ys β F)
        V o.SheepR D.D Vq C' D.X D.jp Fm-
          actualSolarMixed (H:=Up β) (X:=Xs β) (Y:=Ys β F)
            V o.SheepR D.D Vq C' D.X D.jp Fm)+
      (EdvSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
        V o.SheepR D.D Vq C' D.X D.jp true (Fs true)
          -actualSolarSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
            V o.SheepR D.D Vq C' D.X D.jp Fs true)+
      (EdvSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
        V o.SheepR D.D Vq C' D.X D.jp false (Fs false)
          -actualSolarSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
            V o.SheepR D.D Vq C' D.X D.jp Fs false))
    (hK:K=soot_T (forge_P (H:=Up β) (X:=Xs β) (Y:=Ys β F)
           V o.SheepR D.D Vq C' D.X D.jp) ref_A (ref_B x) (ref_Q x) (oV ∘ Fm)
        +soot_T (forgeSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
           V o.SheepR D.D Vq C' D.X D.jp true) ref_A (ref_B x) (ref_Q x) (oV ∘ Fs true)
        +soot_T (forgeSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
           V o.SheepR D.D Vq C' D.X D.jp false) ref_A (ref_B x) (ref_Q x) (oV ∘ Fs false)):
    writ_E E=writ_E (Placement o Ty Lz)+
      radixLinEven (p:=p) (p':=p') (o:=o) Vq u0 (Lunar.pennies F.1) ∧
    writ_K K=roseLinEven (p:=p) (p':=p') (o:=o) Vq u0 (Lunar.pennies F.1):=by
  obtain ⟨hmr,hmk⟩:=mixed_turnExact Ty Vq Fm hm
  obtain ⟨hpr,hpk⟩:=same_turnExact (p:=p) (p':=p') (o:=o) Vq true u0 (Fs true) (hs true)
  obtain ⟨hnr,hnk⟩:=same_turnExact (p:=p) (p':=p') (o:=o) Vq false u0 (Fs false) (hs false)
  -- same_turnExact only uses the selected tag of the solar map;
  -- fun _=>Fs b and Fs have identical b evaluation in carSame.
  constructor
  · rw [hR,writ_k,writ_k,hmr]
    change writ_E (Placement o Ty Lz)+_+_+_=_
    rw [show actualSolarSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
        V o.SheepR D.D Vq C' D.X D.jp Fs true =
      actualSolarSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
        V o.SheepR D.D Vq C' D.X D.jp (fun _=>Fs true) true from rfl,
      show actualSolarSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
        V o.SheepR D.D Vq C' D.X D.jp Fs false =
      actualSolarSame (H:=Up β) (X:=Xs β) (Y:=Ys β F)
        V o.SheepR D.D Vq C' D.X D.jp (fun _=>Fs false) false from rfl,
      hpr,hnr]
    unfold radixLinEven
    simp only [LinearMap.add_apply]
    abel
  · rw [hK]
    change writY (_+_+_)=_
    rw [map_add,map_add]
    change writ_K _+writ_K _+writ_K _=_
    rw [hmk,hpk,hnk]
    unfold roseLinEven
    simp only [LinearMap.add_apply]
    abel

end LunarSame
end Focus
end Pitching
end YM.CF.Py.Rate
