import YM.CF.Vp929.Retag.Arrival
import ActualSmoothRegBudgetJan02

/-! Actual fixed-cutoff scalar-only native top. Same original Used/tiles,
same native owner energy, no raw fermion restoration required when the
physical support is strictly below the fixed Robes.k. Source candidate. -/
noncomputable section
namespace YM.CF.SplitFlag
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
open Tarn Cay Slate Esti Cour Hest Arena Reine Kennel Facet Broc Pec Push.SectorMeasure.Oriented
open Hom Vale Vale.Grace Next.Free Thera Nacre Dial Fock
open Tye Lich Stake Pail Pail.Dew
open Ione Beau Haro Cascade
open scoped Mew
open Jet SU Taxi Rue
open WilsonStartup

variable {n : Side} (c : Clip) (b : BudgetPoint)
    (k : ℝ → ℝ) (κ : ℝ) (z : ℂ) (A : ℂ →L[ℝ] ℝ)

/-- The actual fixed trace collar remainder used in the regular array. -/
def smoothCutRemainderJan02 (t s : ℝ) : ℝ :=
  if 0 < k (2-s) then
    (1-Real.smoothTransition ((s-t^2)/(3*t^2))) *
      (Real.log (k (2-s)/k 2) + κ*s)
  else 0

/-- One original signed Key cutoff contribution, including the literal
closed Healthy mask. On FleetS it agrees with the strict native pingS
mask in the actual regular exponent. Real nonnegative fractional root
is a representation choice; the product over all signed channels is the
original cutoff once, including zero. No derivative of this root at zero. -/
def smoothCutKeyJan02 (i : Key (More n)) (U : Pane n) : ℝ :=
  let s := 2 * SU.group.price (faceValue (i.frame U) i.root)
  let e := if Healthy b.threshold (touched i.root) (i.frame U) then
      smoothCutRemainderJan02 k κ b.threshold s else 0
  Real.rpow (k (2-s)/k 2) share * Real.exp (share*(κ*s-e))

/-- Exact original signed anchor roster in halo B D, with no numerical
nonzero selection. All its true cutoff/flag reads lie in tiles=halo4B D. -/
def smoothCutOwnerJan02 (D : Support (More n)) (U : Pane n) : ℝ :=
  ∏ i : Key (More n), if i.native ∈ halo b.B D then smoothCutKeyJan02 b k κ i U else 1

/-- Same old charge energy with second threshold equal to b: the
mask-difference in tagEnergy vanishes. Unlike old retag Unmasked, we do
not demand Healthy b D (which is impossible for nonempty D⊆flags b). -/
def smoothScalarMintJan02 (D : Support (More n)) (U : Pane n) : ℝ :=
  if D⊆flags b.threshold U then
    A ((smoothCutOwnerJan02 b k κ D U:ℂ) *
      Complex.exp (-z*tagEnergy c b b D U))
  else 0

def smoothScalarEntryJan02 : ForceBudget n := fun i W =>
  if Used b i then moldV n ((#(patch i):ℝ)⁻¹ *
    smoothScalarMintJan02 c b k κ z A (marks i) W.1) else 0

lemma smoothBookSelfJan02 (D : Support (More n)) (U : Pane n) :
    book c b b D U = charge c b D U := by
  unfold book charge
  congr 1
  apply sum_congr rfl
  intro i h
  unfold debt
  simp

lemma smoothTagSelfJan02 (D : Support (More n)) (U : Pane n) :
    tagEnergy c b b D U=(charge c b D U+charge c b D (echo U))/2 := by
  unfold tagEnergy
  rw [smoothBookSelfJan02,smoothBookSelfJan02]

lemma smoothTagPriceJan02 (D : Support (More n)) (U : Pane n)
    (H : Decent c b) (h : D⊆flags b.threshold U) :
    (D.card:ℝ)*gain b ≤ tagEnergy c b b D U := by
  rw [smoothTagSelfJan02 c b D U]
  have hv : D⊆flags b.threshold (echo U) := by rwa [Beau.flags_l]
  linarith [charge_price c b H U D h,charge_price c b H (echo U) D hv]

lemma smoothCutKeyTurnJan02 (s : Signed) (x : Seat n)
    (i : Key (More n)) (U : Pane n) :
    smoothCutKeyJan02 b k κ (Key.perm s x i) U =
      smoothCutKeyJan02 b k κ i (pull s x U) := by
  unfold smoothCutKeyJan02
  rw [Key.oriented]
  rfl

lemma smoothCutOwnerTurnJan02 (s : Signed) (x : Seat n)
    (D : Support (More n)) (U : Pane n) :
    smoothCutOwnerJan02 b k κ (D.image (affine s x)) U =
      smoothCutOwnerJan02 b k κ D (pull s x U) := by
  unfold smoothCutOwnerJan02
  rw [←Equiv.prod_comp (Key.perm s x)]
  apply prod_congr rfl
  intro i h
  simp only [show (Key.perm s x i).native=affine s x i.native from rfl,
    halo_image_mem,smoothCutKeyTurnJan02]

lemma smoothCutKeyGaugeJan02 (i : Key (More n)) (U : Pane n) (g : Seat n→E) :
    smoothCutKeyJan02 b k κ i (gauge g U)=smoothCutKeyJan02 b k κ i U := by
  unfold smoothCutKeyJan02 Key.frame
  rw [pulls_gauge]
  simp only [face_gauge,Gauge.price_conj,Healthy,gauge_flags]

lemma smoothCutOwnerGaugeJan02 (D : Support (More n)) (U : Pane n) (g : Seat n→E) :
    smoothCutOwnerJan02 b k κ D (gauge g U)=smoothCutOwnerJan02 b k κ D U := by
  unfold smoothCutOwnerJan02
  simp_rw [smoothCutKeyGaugeJan02]

lemma smoothScalarMintGaugeJan02 (D : Support (More n)) (U : Pane n) (g : Seat n→E) :
    smoothScalarMintJan02 c b k κ z A D (gauge g U)=
      smoothScalarMintJan02 c b k κ z A D U := by
  unfold smoothScalarMintJan02
  rw [gauge_flags,smoothCutOwnerGaugeJan02,energy_gauge]

lemma smoothCutKeyReadsJan02 (i : Key (More n)) (H : Decent c b) :
    UsesFinal b.threshold (halo b.B {i.native}) (smoothCutKeyJan02 b k κ i) := by
  intro U V he hf
  have hr := i.readable U V he i.root (by simpa [Key.root] using H.radius)
  have hp (W : Pane n) := Face.send_price W i.root i.1 i.native SU.group.price
    SU.group.price_inv (fun h g => SU.group.price_conj g h)
  have hE : i.skin ⊆ halo b.B {i.native} := fun w hw => halo_spec.mpr
    ⟨_,Finset.mem_singleton_self _,(i.nearby hw).trans H.radius⟩
  have hL : Healthy b.threshold i.skin U = Healthy b.threshold i.skin V := by
    refine H03.reads_larger hE (fun X Y _ hY => ?_) U V he hf
    unfold Healthy
    simpa [Finset.disjoint_iff_inter_eq_empty] using
      (show (i.skin ∩ flags b.threshold X=∅)=(i.skin ∩ flags b.threshold Y=∅) from by rw [hY])
  simp only [smoothCutKeyJan02,← Key.spins_healthy,hL,Key.frame,hp,hr]

lemma smoothCutOwnerReadsJan02 (D : Support (More n)) (H : Decent c b)
    (he : 12≤b.B) : LocalOn (tiles b D) (smoothCutOwnerJan02 b k κ D) := by
  intro U V h
  let T := halo (2*b.B) D
  have ht : halo 12 T ⊆ tiles b D := by
    rw [tiles_spec]
    intro x hx
    obtain ⟨y,hy,w⟩:=halo_spec.mp hx
    obtain ⟨z,hz,v⟩:=halo_spec.mp hy
    exact halo_spec.mpr ⟨z,hz,(separation_triangle z y x).trans (by omega)⟩
  have hv : Agrees (↑T) U V :=
    agrees_mono h (Finset.coe_subset.mpr ((halo_subset 12 T).trans ht))
  have hm t := Rill.news U V t ht h
  unfold smoothCutOwnerJan02
  apply prod_congr rfl
  intro i _
  split
  next hi =>
    have hp : halo b.B {i.native} ⊆ T := by
      intro x hx
      obtain ⟨y,hy,hy'⟩:=halo_spec.mp hi
      simp [halo_spec] at hx
      exact halo_spec.mpr ⟨y,hy,(separation_triangle _ i.native _).trans (by omega)⟩
    exact Work.H03.reads_larger hp (smoothCutKeyReadsJan02 c b k κ i H) U V hv (hm _)
  next => rfl

lemma smoothScalarMintReadsJan02 (D : Support (More n)) (H : Decent c b)
    (he : 12≤b.B) : LocalOn (tiles b D) (smoothScalarMintJan02 c b k κ z A D) := by
  intro U V h
  have hh := flags_agree b.threshold U V D (agrees_mono h (tails b D he))
  unfold smoothScalarMintJan02
  rw [show (D⊆flags b.threshold U) ↔ (D⊆flags b.threshold V) from by
    rw [←inter_eq_left,←inter_eq_left,hh],
    smoothCutOwnerReadsJan02 c b k κ D H he U V h,
    energy_reads c b b D H he U V h]

lemma smoothCutRemainderMeasJan02 (hk : Continuous k) (t : ℝ) :
    Measurable (smoothCutRemainderJan02 k κ t) := by
  have h0 : Continuous (fun s : ℝ => k (2-s)) := hk.comp (continuous_const.sub continuous_id)
  unfold smoothCutRemainderJan02
  apply Measurable.ite (isOpen_lt continuous_const h0).measurableSet
  · exact (continuous_const.sub (Real.smoothTransition.continuous.comp
      (((continuous_id.sub continuous_const).div_const _)))).measurable.mul
      ((Real.measurable_log.comp (h0.div_const _).measurable).add (measurable_const.mul measurable_id))
  exact measurable_const

lemma smoothCutKeyMeasJan02 (hk : Continuous k) (i : Key (More n)) :
    Measurable (smoothCutKeyJan02 b k κ i) := by
  let g := fun U : Pane n => 2*SU.group.price (faceValue (i.frame U) i.root)
  have hg : Continuous g := by unfold g Key.frame; fun_prop
  have hc : Measurable fun U : Pane n => Real.rpow (k (2-g U)/k 2) share :=
    (Real.continuous_rpow_const share_pos.le).measurable.comp
      ((hk.comp (continuous_const.sub hg)).div_const _).measurable
  let f := fun U : Pane n => if Healthy b.threshold (touched i.root) (i.frame U)
      then smoothCutRemainderJan02 k κ b.threshold (g U) else 0
  have hf : Measurable f := by
    unfold f
    simp_rw [←Key.spins_healthy]
    exact Measurable.ite (healthy_closed ..).measurableSet
      ((smoothCutRemainderMeasJan02 k κ hk _).comp hg.measurable) measurable_const
  exact hc.mul (Real.measurable_exp.comp
    (measurable_const.mul ((measurable_const.mul hg.measurable).sub hf)))

lemma smoothCutOwnerMeasJan02 (hk : Continuous k) (D : Support (More n)) :
    Measurable (smoothCutOwnerJan02 b k κ D) := by
  unfold smoothCutOwnerJan02
  apply Finset.measurable_prod
  intro i _
  split_ifs
  · exact smoothCutKeyMeasJan02 b k κ hk i
  exact measurable_const

lemma smoothScalarMintMeasJan02 (hk : Continuous k) (D : Support (More n)) :
    Measurable (smoothScalarMintJan02 c b k κ z A D) := by
  unfold smoothScalarMintJan02
  apply Measurable.ite
  · rw [show {U : Pane n | D⊆flags b.threshold U}=
      (⋂ i : D,{U : Pane n | ↑i∈flags b.threshold U}) from by ext; simp [Finset.subset_iff]]
    exact MeasurableSet.iInter fun i => (flags_open ..).measurableSet
  · exact A.continuous.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (smoothCutOwnerMeasJan02 b k κ hk D)).mul
      (Complex.measurable_exp.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (energy_measurable c b b D)))))
  exact measurable_const

lemma smoothScalarShapeJan02 (i : Force n) (σ : ℝ) (hk0 : Continuous k) (H:Decent c b)(he : 12 ≤ b.B)(w:ℝ)
    (hh : ∀ U:Pane n, |smoothScalarMintJan02 c b k κ z A (marks i) U| ≤ offer σ (marks i)) : ForceB b i (smoothScalarEntryJan02 c b k κ z A i) w (quote b i σ):=by
  unfold quote; split
  next hi=>
    let X:=marks i; let T:=tiles b X; let v:=offer σ X; let kk := (#T:ℝ)⁻¹
    have hv:v≥0:=(Real.exp_pos _).le; have hk:kk≥0:=by unfold kk; positivity
    let f:=fun u=> kk*smoothScalarMintJan02 c b k κ z A X u
    have hvid(i':Skye.Orbit n) : smoothScalarEntryJan02 c b k κ z A i i'=moldV n (f i'.1):= by rw [smoothScalarEntryJan02,if_pos hi,hi.2]
    have hl : LocalOn T f:= fun U V h=> congrArg (kk*·) (smoothScalarMintReadsJan02 c b k κ z A X H he U V h)
    refine ⟨fun U V _ _ H _=> by simp_rw [hvid]; exact congrArg _ (hl U V (by rw [show T= patch i from hi.2.symm]; exact H)),fun i'=>?_,fun e=>False.elim (e (by change inspected (marks i) ⊆ patch i; rw [hi.2]; exact tails b (marks i) he)),?_,fun i' h=> ?_,fun V τ g=>?_,fun V=>by rw [hvid]; exact Neutral.one.rsmul _,?_⟩
    · rw [hvid,mon_v]; exact Flour.grainE.smul _
    · rw [funext hvid]; exact (moldV n).continuous.measurable.comp ((Measurable.mul measurable_const (smoothScalarMintMeasJan02 c b k κ z A hk0 X)).comp measurable_fst)
    · contrapose! h; rw [hvid]; unfold f smoothScalarMintJan02; rw [if_neg h,mul_zero,map_zero]
    · simp_rw [hvid]; unfold f; rw [smoothScalarMintGaugeJan02]; change _= paintR _ _ _ ( (kk*smoothScalarMintJan02 c b k κ z A X V) • (1:Cipher n)); rw [map_smul,map_one]; rfl
    refine ⟨fun i=> if i=∅ then kk*v else 0,fun i=>by change 0 ≤ if i=∅ then kk*v else 0; split <;> positivity,fun u _ Z=> ?_,?_⟩
    · simp_rw [hvid,crumbs]; have he(i':tangD n): f (increment u.1 (openG b X i'))= f u.1:= (hl _ _ (frozen b u.1 X i')).symm; change Signs _ _ (fun i' : tangD n=>if Z=∅ then (↑(f (RG.increment u.1 (openG b X i'))):ℂ) else 0) _; simp_rw [he]
      by_cases h:Z=∅; simp_rw [if_pos h]; swap
      · simp_rw [if_neg h]; exact Vale.sign_nil ..
      apply Prism.hail; simpa [Real.norm_eq_abs,f, abs_mul, abs_of_nonneg hk] using mul_le_mul_of_nonneg_left (hh u.1) hk
    simp only [mul_ite,mul_zero,sum_ite_eq', mem_univ, if_true]; change tariff b _ _ ∅*(kk*v)≤ (#(patch i):ℝ)⁻¹*v; rw [hi.2]; simp [Scree.tariff,Scree.endL,kk,T,X]
  next hi=> rw [show smoothScalarEntryJan02 c b k κ z A i=0 from funext fun x=>if_neg hi]; exact Vale.rinsed ..

lemma smoothCutKeyEchoJan02 (i : Key (More n)) (U : Pane n) :
    smoothCutKeyJan02 b k κ i (echo U)=smoothCutKeyJan02 b k κ i U := by
  unfold smoothCutKeyJan02 Key.frame
  rw [echo_p]
  simp_rw [faceValue,echo_t]
  have hc (g : E) : SU.group.price (qG g)=SU.group.price g := Reef.cold g
  simp only [hc,Healthy,Beau.flags_l]

lemma smoothCutOwnerEchoJan02 (D : Support (More n)) (U : Pane n) :
    smoothCutOwnerJan02 b k κ D (echo U)=smoothCutOwnerJan02 b k κ D U := by
  unfold smoothCutOwnerJan02
  simp_rw [smoothCutKeyEchoJan02]

lemma smoothScalarShapeTurnJan02 (i : Force n) (s: Sweep n) (M) (hs:JetS s.s s.charge (detX s.s) M)(V:Pane n)(τ:Ids n):
    smoothScalarEntryJan02 c b k κ z A (moveForce s i) (flashA s V,bun s τ)=paintR s.charge (detX s.s) (prepU (castX s) M (xtra s.charge) n) (smoothScalarEntryJan02 c b k κ z A i (V,τ)):=by
  let t:=(boxA s).symm.toEmbedding; let T:= ((assembly n).embed s.b)
  let D:=marks i; let X:= patch i
  have hp : tiles b (D.map t)=(tiles b D).map t:=by rw [tiles_spec,tiles_spec, show t= (boxA s⁻¹).toEmbedding from rfl,paysT]
  have ht (W:Support (More n)) : W.map (boxA s).toEmbedding=W.image (affine s.s T):= by rw [map_eq_image]; rfl
  have hu: (D.map t).image (affine s.s T)=D:= by rw [←ht]; ext; simp [t]
  let D':= D.map t
  have he : Used b (moveForce s i) ↔ Used b i:=by unfold Used; change Ac.Spark _ D' ∧ X.map t = tiles b D' ↔ _; rw [show tiles b D'=_ from hp, Finset.map_inj,← spark_transport _ D' s.s T,show D'.image _=_ from hu]
  have hm : D'⊆flags b.threshold (flashA s V) ↔ D⊆flags b.threshold V:=by
    unfold D'; rw [flagsA]; simp only [t,map_subset_map]
  have hcut : smoothCutOwnerJan02 b k κ D' (flashA s V)=smoothCutOwnerJan02 b k κ D V:= by
    have hv(r:Bool)(W:Pane n):smoothCutOwnerJan02 b k κ D' (polarT r∘W)=smoothCutOwnerJan02 b k κ D' W:=by
      cases r; rfl; exact smoothCutOwnerEchoJan02 ..
    rw [revoke,hv,←smoothCutOwnerTurnJan02]; exact congrArg (fun y=> smoothCutOwnerJan02 b k κ y V) hu
  have hη : tagEnergy c b b D' (flashA s V)=tagEnergy c b b D V:= by
    have hv(r:Bool)(W:Pane n):tagEnergy c b b D' (polarT r∘W)=tagEnergy c b b D' W:=by cases r; rfl; exact energy_echo ..
    rw [revoke,hv,energy_turn]; exact congrArg (fun y=> tagEnergy c b b y V) hu
  unfold smoothScalarEntryJan02; by_cases h: Used b i
  · rw [if_pos h, if_pos (he.mpr h), show patch (moveForce s i)= X.map t from rfl,card_map]; change moldV n ((#X:ℝ)⁻¹ * smoothScalarMintJan02 c b k κ z A D' (flashA s V))= paintR _ _ _ ((_ * smoothScalarMintJan02 c b k κ z A D V) • (1:Cipher n)); unfold smoothScalarMintJan02; rw [hm,hcut,hη,map_smul,map_one]; rfl
  rw [if_neg (mt he.mp h),if_neg h,map_zero]

private lemma smoothReconstructRecordJan02 (D : Support (More n)) (F:Finset (Force n))(hh : ∀ i∈F, Used b i) (hx : groups D F) : F.image marks = parts (widen b) D ∧ Set.InjOn (@marks n) (↑F) := by
  let L:=F.image marks
  have he(x)(h:x∈L): Ac.Spark (pad (widen b)) x:=by obtain ⟨j,hj,rfl⟩:= mem_image.mp h; exact (hh j hj).1
  have hu := Ac.separates (pad (widen b)) L he (by
    rintro x hx' y hy g; obtain ⟨i,h,rfl⟩:= mem_image.mp hx'; obtain ⟨j,w,rfl⟩:= mem_image.mp hy; change Disjoint (tiles b _) (tiles b _); rw [←(hh i h).2,←(hh j w).2]; exact hx.2 h w (ne_of_apply_ne _ g))
  have ht : L.biUnion id=D:= by unfold L; rw [Finset.image_biUnion]; exact hx.1
  rw [ht] at hu; refine ⟨hu.symm,fun i hi j hj e=> ?_⟩
  obtain ⟨x,h⟩:= i.property.1; by_contra h'
  exact Finset.disjoint_left.mp (hx.2 hi hj h') (i.property.2 h) (j.property.2 (by change x∈ marks j; rw [←e]; exact h))

private lemma smoothInjChoiceJan02 (D : Support (More n)): Injective (record b D):=by
  intro f g h; apply funext; intro i; obtain ⟨j,hj⟩:= (record_mem b D g _).mp (h ▸ ((record_mem b D f _).mpr ⟨i,rfl⟩))
  have e:j=i:= Subtype.ext ((g j).property.2.symm.trans ((congrArg marks hj).trans (f i).property.2)); subst j; exact Subtype.ext hj.symm
private lemma smoothRepresentedJan02 (D : Support (More n)) {F:Finset (Force n)}(h : groups D F)(p : ∀ i∈F, Used b i): F ∈ Set.range (record b D):=by
  obtain ⟨hr,ht⟩:= smoothReconstructRecordJan02 b D F p h
  choose f e using (show ∀ i : parts (widen b) D, ∃ f : Chart b i.val, f.val∈ F from fun i=> by
    obtain ⟨j,hj,h'⟩:= mem_image.mp (show (i.val : Support (More n)) ∈ F.image marks from (by rw [hr]; exact i.property)); exact ⟨⟨j,p j hj,h'⟩,hj⟩)
  refine ⟨f, Finset.Subset.antisymm (fun i H=> ?_) fun i H=>?_⟩
  · obtain ⟨i,rfl⟩:= (record_mem b D f _).mp H; exact e i
  let x : parts (widen b) D:=⟨marks i, hr ▸ mem_image_of_mem marks H⟩; exact (record_mem b D f _).mpr ⟨x,ht (e x) H (f x).property.2⟩

lemma smoothSumChartJan02 (V : Orbit n) (X : Support (More n)) (hv : Ac.Spark (pad (widen b)) X) : (∑ f:Chart b X, smoothScalarEntryJan02 c b k κ z A f.val V) = moldV n (smoothScalarMintJan02 c b k κ z A X V.1):= by
  have hu:(0:ℝ)<(tiles b X).card:= by exact_mod_cast card_pos.mpr (hv.1.mono (subset_region ..))
  have he(f:Chart b X): smoothScalarEntryJan02 c b k κ z A f.val V= (#(tiles b X):ℝ)⁻¹ • moldV n (smoothScalarMintJan02 c b k κ z A X V.1):= by rw [smoothScalarEntryJan02,if_pos f.property.1,f.property.1.2,f.property.2,← smul_eq_mul, map_smul]
  simp_rw [he,sum_const,card_univ,Fintype.card_congr (chart_equiv b X hv).some,Fintype.card_coe]; rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,mul_inv_cancel₀ (ne_of_gt hu),one_smul]
lemma smoothRegistryJan02 (V : Orbit n) (hv:Rue.FleetS b.threshold V.1) : fueled b (smoothScalarEntryJan02 c b k κ z A) V= ∏ D∈parts (widen b) (flags b.threshold V.1), moldV n (smoothScalarMintJan02 c b k κ z A D V.1):=by
  let D:=flags b.threshold V.1; let F(Mx:Support (More n)) := moldV n (smoothScalarMintJan02 c b k κ z A Mx V.1)
  have he : (∏ i∈parts (widen b) D,F i) = ∑ f:Charting b D, ∏ i : parts (widen b) D, smoothScalarEntryJan02 c b k κ z A (f i).val V:=by rw [←prod_coe_sort]; simp_rw [show ∀ i : parts (widen b) D,F i.val=_ from fun i=> (smoothSumChartJan02 c b k κ z A V i.val (Ac.lives (pad (widen b)) D i.property).2).symm]; rw [Fintype.prod_sum]
  rw [fueled]; change _=∏ i∈parts (widen b) D,F i; rw [he]; symm
  -- only registrars
  refine Fintype.sum_of_injective (record b D) (smoothInjChoiceJan02 b D) _ _ (fun i hi=> ?_) fun i=>?_
  · split_ifs with h; swap; · rfl
    by_contra he; apply hi; refine smoothRepresentedJan02 b D h fun j hj=>?_ ; by_contra hj'; have hx:clamp b j (smoothScalarEntryJan02 c b k κ z A j) V=0:=by unfold clamp; split; exact if_neg hj'; rfl
    exact he (prod_eq_zero hj hx)
  rw [if_pos (show coverF b _ V.1 ∧ _ from ⟨(recorded b D i).1,(recorded b D i).2⟩),record,prod_image (record_inj b D i).injOn]; exact prod_congr rfl fun j _=> (unclamp b V hv j (i j) _).symm

lemma smoothScalarEarnsJan02 (σ γ w : ℝ) (hk0 : Continuous k)
    (H0:Decent c b) (hr:12 ≤ b.B) (H: TagRoom b (σ:=σ) (γ:=γ))
    (hh : ∀ (D:Support (More n)) U,
      |smoothScalarMintJan02 c b k κ z A D U| ≤ offer σ D) :
    Dark Utrue (smoothScalarEntryJan02 (n:=n) c b k κ z A) b w (Real.exp γ-1) :=
  ⟨⟨fun i=> quote b i σ,
    fun i=> smoothScalarShapeJan02 c b k κ z A i σ hk0 H0 hr w (hh _),
    fun x=> TagRoom.earns b H x⟩,
    fun s _ M hs i V τ _ => smoothScalarShapeTurnJan02 c b k κ z A i s M hs V τ⟩

abbrev smoothScalarTopTagJan02 (z:ℂ): Pair (Corr n):=
 ((0,smoothScalarEntryJan02 c b k κ z Complex.reCLM),
  (0,smoothScalarEntryJan02 c b k κ z Complex.imCLM))

lemma smoothScalarTopRealJan02 (β:ℝ) :
    (smoothScalarTopTagJan02 (n:=n) c b k κ β).2=0:=by
  refine Prod.ext rfl ?_; funext i x; change smoothScalarEntryJan02 _ _ _ _ _ _ i x=0
  unfold smoothScalarEntryJan02; split; swap; rfl
  unfold smoothScalarMintJan02; split_ifs
  rw [←Complex.ofReal_neg,←Complex.ofReal_mul,←Complex.ofReal_exp,←Complex.ofReal_mul,
    show ∀ v:ℝ,Complex.imCLM (v:ℂ)=0 from fun _=>rfl,mul_zero,map_zero]
  rw [mul_zero,map_zero]

lemma smoothScalarTopHoloJan02 (Z:Set ℂ)(f:ℂ→ℂ)(H:IsOpen Z)
    (h:DifferentiableOn ℂ f Z) :
    HoloCorr (s:=n) Z (smoothScalarTopTagJan02 c b k κ ∘ f):=by
  constructor
  · intro i v; change Holo Z (fun _=> ((0:Cipher n),0)); exact ⟨differentiableOn_const _,differentiableOn_const _⟩
  intro i v; let D:=marks i
  let G(z:ℂ):= if Used b i ∧ D⊆flags b.threshold v.1 then
     (((#(patch i):ℝ)⁻¹ * smoothCutOwnerJan02 b k κ D v.1:ℝ):ℂ) *
        Complex.exp (-f z* tagEnergy c b b D v.1) else 0
  have he(z:ℂ)(A:ℂ→L[ℝ]ℝ): smoothScalarEntryJan02 c b k κ (f z) A i v= (A (G z)) • 1:=by
    unfold G smoothScalarEntryJan02 smoothScalarMintJan02
    split_ifs <;>(try simp only [map_zero,mul_zero,zero_smul]) <;>
      first | rfl | (rw [Complex.ofReal_mul,mul_assoc,
        show ∀ (z:ℂ)(x:ℝ),(x:ℂ)*z=x • z from fun z x=> (Complex.real_smul ..).symm,map_smul]; rfl) | tauto
  have hg:DifferentiableOn ℂ G Z:=by unfold G; split
    exact DifferentiableOn.const_mul ((h.neg.mul (differentiableOn_const _)).cexp) _
    exact differentiableOn_const _
  change Holo Z (fun z=> (smoothScalarEntryJan02 _ _ _ _ (f z) _ i v,
    smoothScalarEntryJan02 _ _ _ _ (f z) _ i v))
  dsimp only [Holo,Pair.plus,Pair.minus,Complex.reCLM_apply,Complex.imCLM_apply]
  simp_rw [he,Complex.reCLM_apply,Complex.imCLM_apply,← Complex.coe_smul,smul_smul,
    ← add_smul,←sub_smul,mul_comm Complex.I,Complex.re_add_im]
  constructor
  · exact hg.smul (differentiableOn_const _)
  have hp : DifferentiableOn ℂ (starRingEnd ℂ ∘ G ∘ starRingEnd ℂ) ((starRingEnd ℂ) ⁻¹' Z):=
    fun z hz=> (differentiableAt_conj_conj_iff.mpr
      ((hg _ hz).differentiableAt (H.mem_nhds hz))).differentiableWithinAt
  apply (hp.smul (differentiableOn_const (1:Cipher n))).congr
  intro y _; congr 1; apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

/-- The cutoff cost is paid from the same existing strong seed price.
This is not an extra rarity or a new owner. -/
lemma smoothScalarMintPriceJan02 (σ C : ℝ) (D : Support (More n)) (U : Pane n)
    (H : Decent c b) (hA : ∀ x, |A x| ≤ ‖x‖)
    (hb : 0 ≤ z.re)
    (hC : |smoothCutOwnerJan02 b k κ D U| ≤ Real.exp (C*D.card))
    (hσ : σ ≤ z.re*gain b-C) :
    |smoothScalarMintJan02 c b k κ z A D U| ≤ offer σ D := by
  unfold smoothScalarMintJan02 offer
  split
  next hd =>
    apply (hA _).trans
    rw [norm_mul,Complex.norm_real,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re]
    have he := mul_le_mul_of_nonneg_left (smoothTagPriceJan02 c b D U H hd) hb
    calc
      |smoothCutOwnerJan02 b k κ D U| * Real.exp (-z.re * tagEnergy c b b D U)
          ≤ Real.exp (C*D.card) * Real.exp (-z.re * tagEnergy c b b D U) :=
            mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
      _ ≤ Real.exp (-σ*D.card) := by
        rw [←Real.exp_add,Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_right hσ (show (0:ℝ) ≤ D.card by positivity)]
  · rw [abs_zero]; positivity

/-- Exact widened-owner version of original WilsonStartup.charge_sum.
The original parts are wider, but the owned exponent key radius is unchanged. -/
lemma smoothChargeSumJan02 (U : Pane n) (H : Decent c b) :
    ∑ D ∈ parts (widen b) (flags b.threshold U), charge c b D U =
      share * ∑ i : Key (More n), Key.owed c b i U := by
  let D := flags b.threshold U
  unfold charge; rw [← Finset.mul_sum,Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb(q : Support (More n)) : halo b.B q ⊆ region (widen b) q := by
    change halo _ _ ⊆ tiles b q
    rw [tiles_spec]
    exact Corona.halo_mono (by omega) (Subset.refl _)
  by_cases hx : i.native ∈ halo b.B D
  · obtain ⟨x,hx,he⟩ := halo_spec.mp hx
    let Y := Ac.burst (pad (widen b)) D x
    have hY : Y ∈ parts (widen b) D := Finset.mem_image_of_mem _ hx
    have hy : i.native ∈ halo b.B Y :=
      halo_spec.mpr ⟨x,(Ac.bright ..).mpr ⟨hx,.refl⟩,he⟩
    rw [Finset.sum_eq_single_of_mem Y hY _, if_pos hy]
    intro z hz hn; rw [if_neg]
    exact fun h => Finset.disjoint_left.mp (Ac.separate _ D hz hY hn) (hb z h) (hb Y hy)
  have ht (Y : Support (More n)) (hY : Y ∈ parts (widen b) D) :
      i.native ∉ halo b.B Y := by
    intro h; obtain ⟨y,hy,hz⟩ := halo_spec.mp h
    exact hx (halo_spec.mpr ⟨y,(Ac.lives (pad (widen b)) D hY).1 hy,hz⟩)
  rw [Key.owed_zero c b i H hx]
  exact Finset.sum_eq_zero (fun Y hY => if_neg (ht Y hY))

end YM.CF.SplitFlag
end
