import YM.CF.Vp929.Retag.NativeRegularStart
import YM.CF.Vp929.Retag.NativeSoftStart
import YM.CF.Vp929.Retag.Arrival
import YM.CF.Taxi.Visa
import YM.CF.Matter.Average
import YM.CF.Toron.Turn

/-! Fixed-radius smooth scalar startup for the actual `Branch.start` receiver.
This is a work-in-progress source until replay against the complete native dependency chain. -/
noncomputable section
namespace YM.CF.SplitFlag.SoftStart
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
open Ione Beau Haro Cascade
open scoped Mew
open Jet SU Taxi Rue
open WilsonStartup

open YM RG Lattice Wilson CF Skye Scree Taxi WilsonStartup Reef
open YM.CF.Py.Rate Fixed.Voltage
open scoped ComplexConjugate
open scoped Classical

variable {n : Side} (b : BudgetPoint) (c : Clip)




/-! Candidate scalar endpoint identity on FleetS. This imports the two
candidate native receivers; the registry and symmetrized-channel patches
are required. No all-pointwise equality at threshold is asserted. -/
lemma soft_sum_chart (collar : SU.E → ℝ) (z : ℂ) (A : ℂ →L[ℝ] ℝ)
    (V : Orbit n) (X : Support (More n)) (hX : Ac.Spark (pad (widen b)) X) :
    (∑ f:Chart b X,forceEntry b c collar z A f.val V) =
      moldV n (A (hardPayload b c collar z X V.1)) := by
  have hu : (0:ℝ)<(tiles b X).card := by
    exact_mod_cast card_pos.mpr (hX.1.mono (subset_region ..))
  have he (f : Chart b X) :
      forceEntry b c collar z A f.val V =
      (#(tiles b X):ℝ)⁻¹ • moldV n (A (hardPayload b c collar z X V.1)) := by
    rw [forceEntry,if_pos f.property.1,f.property.1.2,f.property.2,←smul_eq_mul,map_smul]
  simp_rw [he,sum_const,card_univ,Fintype.card_congr (chart_equiv b X hX).some,Fintype.card_coe]
  rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ (ne_of_gt hu),one_smul]

lemma soft_registry (collar : SU.E → ℝ) (z : ℂ) (A : ℂ →L[ℝ] ℝ)
    (V : Orbit n) (hv : Rue.FleetS b.threshold V.1) :
    fueled b (forceEntry b c collar z A) V =
      ∏ D∈parts (widen b) (flags b.threshold V.1),
        moldV n (A (hardPayload b c collar z D V.1)) := by
  refine registry_of_charts b V hv _ _ (fun i hi=>?_) (fun X hX=>soft_sum_chart b c collar z A V X hX)
  unfold forceEntry; rw [if_neg hi]

/-- Widening the compulsory component graph does not increase the
old halo-B charge multiplicity: each owed anchor remains owned exactly
once. This is the direct proof of Start.charge_sum with widened graph. -/
lemma widened_charge_sum (h : Decent c b) (U : Pane n) :
    ∑ q∈parts (widen b) (flags b.threshold U),charge c b q U =
      share * ∑ i : Key (More n),Key.owed c b i U := by
  let D := flags b.threshold U
  have hb (q : Support (More n)) : halo b.B q ⊆ region (widen b) q := by
    change halo _ _ ⊆ tiles b q
    rw [tiles_spec]
    exact Corona.halo_mono (by omega) (Subset.refl _)
  unfold charge
  rw [←Finset.mul_sum,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _=>?_
  by_cases hx : i.native ∈ halo b.B D
  · obtain ⟨x,hx,he⟩ := halo_spec.mp hx
    let Y := Ac.burst (pad (widen b)) D x
    have hY : Y∈parts (widen b) D := Finset.mem_image_of_mem _ hx
    have hy : i.native∈halo b.B Y := halo_spec.mpr ⟨x,(Ac.bright ..).mpr ⟨hx,.refl⟩,he⟩
    change (∑ q∈parts (widen b) D, _) = _
    rw [Finset.sum_eq_single_of_mem Y hY _,if_pos hy]
    intro q hq hne
    rw [if_neg]
    exact fun h=>Finset.disjoint_left.mp (Ac.separate (pad (widen b)) D hq hY hne) (hb q h) (hb Y hy)
  have ht (Y : Support (More n)) (hY : Y∈parts (widen b) D) :
      i.native ∉ halo b.B Y := by
    intro h
    obtain ⟨y,hy,hz⟩ := halo_spec.mp h
    exact hx (halo_spec.mpr ⟨y,(Ac.lives (pad (widen b)) D hY).1 hy,hz⟩)
  rw [Key.owed_zero c b i h hx]
  exact Finset.sum_eq_zero fun Y hY=>if_neg (ht Y hY)

lemma tagEnergy_start_sum (h : Decent c b) (U : Pane n) :
    ∑ q∈parts (widen b) (flags b.threshold U),tagEnergy c b b q U =
      (share * ∑ i : Key (More n),Key.owed c b i U +
       share * ∑ i : Key (More n),Key.owed c b i (echo U))/2 := by
  have he : (∑ q∈parts (widen b) (flags b.threshold U),charge c b q (echo U)) =
      share * ∑ i : Key (More n),Key.owed c b i (echo U) := by
    rw [←show flags b.threshold (echo U) = flags b.threshold U from Beau.flags_l ..]
    exact widened_charge_sum b c h (echo U)
  simp_rw [debt_same]
  rw [sum_div,sum_add_distrib,widened_charge_sum b c h U,he]

/-- A plaquette with nonunit collar is strictly bad for the running t.
All of its fine touched vertices belong to the same compulsory widened
component. This is the actual unique owner, not an arbitrary anchor. -/
lemma collar_owner (collar : SU.E → ℝ)
    (hcol : ∀ u, SU.group.chord u ≤ b.threshold → collar u = 1)
    (U : Pane n) (p : Cell (More n)) (hp : collar (faceValue U p) ≠ 1) :
    ∃ D∈parts (widen b) (flags b.threshold U), touched p ⊆ D := by
  have hbad : b.threshold < SU.group.chord (faceValue U p) :=
    lt_of_not_ge fun h=>hp (hcol _ h)
  let D := flags b.threshold U
  have hflags : touched p ⊆ D := fun x hx => (flags_spec ..).mpr ⟨p,hx,hbad⟩
  have ha : p.1 ∈ D := hflags (anchor_visit p)
  let Y := Ac.burst (pad (widen b)) D p.1
  refine ⟨Y,Finset.mem_image_of_mem _ ha,fun y hy=>?_⟩
  apply (Ac.bright ..).mpr
  refine ⟨hflags hy,.single ⟨ha,hflags hy,p.1,?_,?_⟩⟩
  · exact (mem_pad ..).mpr (by simp)
  · exact (mem_pad ..).mpr (by
      have he := visit_near p hy
      have hB := b.B_pos
      simp only [widen]
      rw [separation_comm]
      omega)

/-- Native specialization of the independently checked factor_cutoff
proof: disjoint compulsory supports contain every nonunit factor. -/
lemma collar_factor (collar : SU.E → ℝ)
    (hcol : ∀ u, SU.group.chord u ≤ b.threshold → collar u = 1) (U : Pane n) :
    (∏ D∈parts (widen b) (flags b.threshold U),collarProduct collar D U) =
      ∏ p : Cell (More n),collar (faceValue U p) := by
  classical
  let P := parts (widen b) (flags b.threshold U)
  let f (D : Support (More n)) := Finset.univ.filter (fun p : Cell (More n)=>touched p⊆D)
  have hd : (↑P : Set (Support (More n))).PairwiseDisjoint f := by
    intro A hA B hB hAB
    refine Finset.disjoint_left.mpr ?_
    intro p hpa hpb
    have ha := (Finset.mem_filter.mp hpa).2 (anchor_visit p)
    have hb := (Finset.mem_filter.mp hpb).2 (anchor_visit p)
    exact Finset.disjoint_left.mp (Ac.separate _ _ hA hB hAB)
      (subset_region _ _ ha) (subset_region _ _ hb)
  unfold collarProduct
  change (∏ D∈P,∏ p∈f D,collar (faceValue U p)) = _
  rw [←Finset.prod_biUnion hd]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro p _ hp
  by_contra h
  obtain ⟨D,hD,hsub⟩ := collar_owner b collar hcol U p h
  exact hp (Finset.mem_biUnion.mpr ⟨D,hD,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsub⟩⟩)

lemma hardPayload_real (collar : SU.E → ℝ) (β : ℝ)
    (D : Support (More n)) (U : Pane n) (hD : D⊆flags b.threshold U) :
    Complex.reCLM (hardPayload b c collar (β:ℂ) D U) =
       collarProduct collar D U * Real.exp (-β*tagEnergy c b b D U) := by
  unfold hardPayload
  rw [if_pos hD,←Complex.ofReal_neg,←Complex.ofReal_mul,←Complex.ofReal_exp,
    ←Complex.ofReal_mul]
  rfl

lemma soft_fueled_scalar (collar : SU.E → ℝ)
    (hcol : ∀ u, SU.group.chord u ≤ b.threshold → collar u = 1)
    (β : ℝ) (V : Orbit n) (hv : Rue.FleetS b.threshold V.1) :
    fueled b (forceEntry b c collar (β:ℂ) Complex.reCLM) V =
      moldV n ((∏ p : Cell (More n),collar (faceValue V.1 p)) *
        Real.exp (-β*∑ D∈parts (widen b) (flags b.threshold V.1),tagEnergy c b b D V.1)) := by
  rw [soft_registry b c collar _ _ V hv]
  have he :
      (∏ D∈parts (widen b) (flags b.threshold V.1),
        moldV n (Complex.reCLM (hardPayload b c collar (β:ℂ) D V.1))) =
      ∏ D∈parts (widen b) (flags b.threshold V.1),
        moldV n (collarProduct collar D V.1*Real.exp (-β*tagEnergy c b b D V.1)) := by
    refine prod_congr rfl fun D hD=>?_
    rw [hardPayload_real b c collar β D V.1 (Ac.lives _ _ hD).1]
  rw [he]
  -- moldV is the real algebraMap into the scalar part of Cipher.
  have hm (v : ℝ) : moldV n v=(algebraMap ℝ (Cipher n)) v :=
    (Algebra.algebraMap_eq_smul_one _).symm
  simp_rw [hm,←map_prod]
  congr 1
  rw [Finset.prod_mul_distrib,collar_factor b collar hcol V.1,←Real.exp_sum,←Finset.mul_sum]

/-- On FleetS the native strict regular mask equals the startup Healthy
mask. Exact finite reindex over signed-key fibres preserves the full
negative Wilson startup residual with no additional factors. -/
lemma regular_exponent (β : ℝ) (U : Pane n) (hU : Rue.FleetS b.threshold U) :
    exponentL b (regularEntry c β) U =
      moldV n (-Start.weight c β *
        ∑ i : Key (More n),masked b.threshold i.skin (i.accrual (G:=SU.group)) U) := by
  classical
  have he (X : Hub n) :
      numbE b.threshold X.val.2 (regularEntry c β X) U =
        moldV n (∑ i∈keyFibre X, masked b.threshold i.skin (signedResidual c β i) U) := by
    by_cases h : Healthy b.threshold X.val.2 U
    · unfold numbE
      rw [Set.indicator_of_mem (show pingS b.threshold X.val.2 U from (shoreK _ _ hU _).mp h)]
      unfold regularEntry Function.comp_def regularScalar
      rw [Finset.sum_apply]
      congr 1
      refine sum_congr rfl fun i hi=>?_
      have hh := (Finset.mem_filter.mp hi).2
      have h1 : i.skin = X.val.2 := congrArg (fun X : Hub n=>X.val.2) hh
      rw [masked_eq _ _ _ _ (h1.symm ▸ h)]
    · unfold numbE
      rw [Set.indicator_of_notMem (show ¬pingS b.threshold X.val.2 U from mt (shoreK _ _ hU _).mpr h)]
      have h1 : (∑ i∈keyFibre X, masked b.threshold i.skin (signedResidual c β i) U)=0 := by
        refine sum_eq_zero fun i hi=>?_
        have hh := (Finset.mem_filter.mp hi).2
        have hs : i.skin = X.val.2 := congrArg (fun X : Hub n=>X.val.2) hh
        rw [masked_ne _ _ _ _ (hs.symm ▸ h)]
      rw [h1,map_zero]
  unfold exponentL
  simp_rw [he]
  rw [←map_sum]
  congr 1
  unfold keyFibre
  rw [Finset.sum_fiberwise_of_maps_to (fun i (_ : i ∈ (Finset.univ : Finset (Key (More n)))) =>
    Finset.mem_univ (keyHub i))]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _=>?_
  by_cases h : Healthy b.threshold i.skin U
  · rw [masked_eq _ _ _ _ h,masked_eq _ _ _ _ h]
    rfl
  · rw [masked_ne _ _ _ _ h,masked_ne _ _ _ _ h,mul_zero]

lemma residual_mask_echo (U : Pane n) (i : Key (More n)) :
    masked b.threshold i.skin (i.accrual (G:=SU.group)) (echo U) =
    masked b.threshold i.skin (i.accrual (G:=SU.group)) U := by
  have he : Healthy b.threshold i.skin (echo U) ↔ Healthy b.threshold i.skin U := by
    unfold Healthy
    rw [Beau.flags_l]
  by_cases h : Healthy b.threshold i.skin U
  · rw [masked_eq _ _ _ _ (he.mpr h),masked_eq _ _ _ _ h,accrual_echo]
  · rw [masked_ne _ _ _ _ (mt he.mp h),masked_ne _ _ _ _ h]

/-- The actual CP-symmetrized native channel, negative regular exponent,
and compulsory widened hard debt sum equal the full Wilson action.
Every term comes from the source decomposition; no fitted coefficient. -/
lemma scalar_channel_balance (β : ℝ) (U : Pane n) (h : Decent c b) :
    (Reef.solvent (Design.top SU.group c)).inChannels c b β U +
      Start.weight c β *
        (∑ i : Key (More n),masked b.threshold i.skin (i.accrual (G:=SU.group)) U) +
      β*(∑ D∈parts (widen b) (flags b.threshold U),tagEnergy c b b D U) =
      β*Wilson.energy U := by
  have hu := channel_split c b U h.direct β
  have he := channel_split c b (echo U) h.direct β
  have henergy : Wilson.energy (echo U) = Wilson.energy U := by
    unfold Wilson.energy
    simp only [faceValue,Reef.echo_t,Reef.cold]
  simp_rw [residual_mask_echo b U,henergy] at he
  rw [solvent_channels_echo c b β U h.direct,tagEnergy_start_sum b c h U,Start.weight]
  linear_combination hu/2 + he/2

namespace ScalarCipher
open CF.BPress.Vesper.DoughBag
lemma mul (a d : ℝ) :
    moldV n a * moldV n d = moldV n (a*d) := by
  rw [mon_v,mon_v,mon_v,Complex.ofReal_mul,wee_mul]
lemma exp (a : ℝ) :
    NormedSpace.exp (moldV n a) = moldV n (Real.exp a) := by
  rw [mon_v,mon_v,Complex.ofReal_exp,hollow_exp]
end ScalarCipher

variable {K : Teller SU.group} {R : Patch} {L : ChartRatio SU.group}
    {W : Grace K R L} {d k : ℝ} {m B : Side}
    {U : Grasp W.U B d} {S : Loom (mid m B)}
    {l : ℕ} (roof : Roof (mid m B) k d l S)
    (size : U.roundZ ≤ (mid m B).val)
    (b₀ : BudgetPoint) (collar : SU.E → ℝ)
    (hcol : ∀ u, SU.group.chord u ≤ b₀.threshold → collar u = 1)
    (hsupp : ∀ u, collar u ≠ 0 → SU.group.chord u < k)

/-- The actual scalar top GramM density on the peeled FleetS stratum.
Its source is the normalized physical Wilson scalar times the raw ket.
The only repair comparison is on nonzero fixed-collar support. -/
lemma fixedStart_density
    (hd : Decent K.top.clip b₀) (β : ℝ) (V : Orbit (mid m B))
    (hv : Rue.FleetS b₀.threshold V.1) :
    denZ (construct b₀ (W.L.path 0) K.top.clip (vanilla _) β
      (fixedStart b₀ K.top.clip collar (β:ℂ)).1 0) U S V =
      (((Wilson.bare β V.1*∏ p : Cell (More (mid m B)),collar (faceValue V.1 p)):ℝ):ℂ) •
      changeM U V.1 babyM := by
  classical
  let c := K.top.clip
  let Y := construct b₀ (W.L.path 0) c (vanilla _) β
      (fixedStart b₀ c collar (β:ℂ)).1 0
  let Q := ∏ p : Cell (More (mid m B)),collar (faceValue V.1 p)
  let E := Start.weight c β *
      (∑ i : Key (More (mid m B)),masked b₀.threshold i.skin (i.accrual (G:=SU.group)) V.1)
  let H := β*(∑ D∈parts (widen b₀) (flags b₀.threshold V.1),tagEnergy c b₀ b₀ D V.1)
  let Δ := Q * Real.exp (-E-H)
  have hb : Y.board V = moldV _ Δ := by
    unfold GramM.board
    change NormedSpace.exp (exponentL b₀ (regularEntry c β) V.1+exponentL b₀ 0 V.1) *
      fueled b₀ (forceEntry b₀ c collar (β:ℂ) Complex.reCLM) V = _
    rw [regular_exponent b₀ c β V.1 hv,still_Footprint,add_zero,
      soft_fueled_scalar b₀ c collar hcol β V hv,ScalarCipher.exp,ScalarCipher.mul]
    congr 1
    unfold E H Q Δ
    rw [sub_eq_add_neg,Real.exp_add]
    ring
  let Z := spar K.j babyM (S V)
  have hZ : IsStarProjection Z := (U.broadness _ size _).projection _ (roof.paid _)
  have hT : tank Z (Y.board V) = (Δ:ℂ) • 1 := by
    rw [hb,tank_eq _ _ hZ,mon_v]
    change _ = _
    rw [map_smul,map_one]
  change Complex.exp (Y.betaL S V) • acts (tank Z (Y.board V)) (relV U (vanilla _) (S V)) = _
  rw [hT,act_smul,act_one,smul_smul,Vale.curtain U l S roof size]
  have hbeta : Y.betaL S V = -((Reef.solvent (Design.top SU.group c)).inChannels c b₀ β V.1:ℂ) := by
    unfold GramM.betaL GramM.H0
    change 0-↑((W.L.path 0).inChannels c b₀ β V.1)-Pec.pigment 0 (S V)=_
    rw [W.L.born,pig_b,sub_zero,zero_sub]
  rw [hbeta]
  have hcoef : Complex.exp (-((Reef.solvent (Design.top SU.group c)).inChannels c b₀ β V.1:ℂ)) *
      (Δ:ℂ) = ((Wilson.bare β V.1*Q:ℝ):ℂ) := by
    rw [←Complex.ofReal_neg,←Complex.ofReal_exp,←Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    unfold Δ Wilson.bare
    calc
      Real.exp (-((Reef.solvent (Design.top SU.group c)).inChannels c b₀ β V.1)) *
          (Q * Real.exp (-E-H)) =
        Q * (Real.exp (-((Reef.solvent (Design.top SU.group c)).inChannels c b₀ β V.1)) *
          Real.exp (-E-H)) := by ring
      _ = Q * Real.exp (-β*Wilson.energy V.1) := by
        rw [←Real.exp_add]
        congr 1
        unfold E H
        linarith only [scalar_channel_balance b₀ c β V.1 hd]
      _ = _ := mul_comm _ _
  rw [hcoef]
  by_cases hQ : Q=0
  · rw [hQ,mul_zero,Complex.ofReal_zero,zero_smul,zero_smul]
  have hf : flags k V.1=∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi=>?_
    obtain ⟨p,_,hp⟩ := (flags_spec ..).mp hi
    have hp0 : collar (faceValue V.1 p) ≠ 0 := by
      intro h
      exact hQ (Finset.prod_eq_zero (Finset.mem_univ p) h)
    exact (not_lt_of_ge hp.le) (hsupp _ hp0)
  have hread : S V=V.1 := funext fun i=>roof.lamp V.1 V.2 i (by simp [hf])
  rw [hread]

end YM.CF.SplitFlag.SoftStart
