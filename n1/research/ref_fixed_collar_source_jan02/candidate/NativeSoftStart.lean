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
open YM.CF.Py.Rate
open scoped Classical

variable {n : Side} (b : BudgetPoint) (c : Clip)


/-- Direct fixed-collar cutoff used by NativeSoftFrame, with precisely
the three native sweep symmetries needed by the hard receiver. -/
def traceCollar (ψ : ℝ → ℝ) (r : ℝ) (u : SU.E) : ℝ :=
  ψ (SU.group.chord u ^ 2 / r^2)

lemma traceCollar_inv (ψ : ℝ → ℝ) (r : ℝ) (u : SU.E) :
    traceCollar ψ r u⁻¹ = traceCollar ψ r u := by
  unfold traceCollar
  rw [Gauge.chord_inv]

lemma traceCollar_conj (ψ : ℝ → ℝ) (r : ℝ) (g u : SU.E) :
    traceCollar ψ r (g*u*g⁻¹) = traceCollar ψ r u := by
  unfold traceCollar
  rw [Gauge.chord_conj]

lemma traceCollar_echo (ψ : ℝ → ℝ) (r : ℝ) (u : SU.E) :
    traceCollar ψ r (qG u) = traceCollar ψ r u := by
  unfold traceCollar
  rw [Reef.cool]


/-- In SU(2), complex conjugation is exactly a fixed inner automorphism.
Toron.corner comes from adjugate = star, with determinant one; the
half-turn is SU.unitaryRow 0 1. In particular, existing class-function
residuals are echo-invariant, not merely approximately so. -/
def echoAxis : SU.E := SU.unitaryRow 0 1 (by simp)

lemma echo_inner (u : SU.E) : qG u = echoAxis * u * echoAxis⁻¹ := by
  obtain ⟨ha,hb⟩ := Toron.corner u
  have hu : SU.fund u =
      !![SU.fund u 0 0,SU.fund u 0 1;-star (SU.fund u 0 1),star (SU.fund u 0 0)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha,hb]
  have hj : SU.fund echoAxis = !![0,1;-1,0] := by
    unfold echoAxis; rw [SU.row_fund]; simp
  have hk : star (SU.fund echoAxis) = !![0,-1;1,0] := by
    rw [hj]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  apply Spire.fund_inj
  rw [show SU.fund (qG u) = cc (SU.fund u) from Reef.mat_g u,
    SU.fund_mul,SU.fund_mul,SU.fund_inv,hk,hj,hu]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cc,Matrix.mul_apply,Fin.sum_univ_two]

lemma accrual_echo (i : Key (More n)) (U : Pane n) :
    i.accrual (G:=SU.group) (echo U) = i.accrual (G:=SU.group) U := by
  rw [Key.accrual_def]
  unfold residual
  simp only [faceValue, Reef.echo_t]
  rw [echo_inner, surplus_conjugate]

/-- Multipliers live on complete touched supports and hence on a unique
compulsory packet. They are not distributed to anchor choices. -/
def collarProduct (collar : SU.E → ℝ) (D : Support (More n)) (U : Pane n) : ℝ :=
  ∏ p ∈ (Finset.univ.filter fun p : Cell (More n) => touched p ⊆ D), collar (faceValue U p)

lemma collarProduct_nonneg (collar : SU.E → ℝ) (hc : ∀ u, 0 ≤ collar u)
    (D : Support (More n)) (U : Pane n) : 0 ≤ collarProduct collar D U := by
  unfold collarProduct
  exact Finset.prod_nonneg (fun _ _ => hc _)

lemma collarProduct_le_one (collar : SU.E → ℝ) (hc : ∀ u, 0 ≤ collar u ∧ collar u ≤ 1)
    (D : Support (More n)) (U : Pane n) : collarProduct collar D U ≤ 1 := by
  unfold collarProduct
  exact Finset.prod_le_one (fun _ _ => (hc _).1) (fun _ _ => (hc _).2)

lemma collarProduct_local (collar : SU.E → ℝ) (D : Support (More n)) :
    LocalOn D (collarProduct collar D : Pane n → ℝ) := by
  intro U V h
  unfold collarProduct
  refine Finset.prod_congr rfl (fun p hp => congrArg collar ?_)
  exact face_local p U V (agrees_mono h (Finset.mem_filter.mp hp).2)

/-- Use the actual signed/echo debt at identical old and new thresholds. This
removes retag liabilities, and is exactly the startup forced charge. -/
lemma debt_same (D : Support (More n)) (U : Pane n) :
    tagEnergy c b b D U = (charge c b D U + charge c b D (echo U)) / 2 := by
  unfold tagEnergy book charge debt
  simp only [sub_self, mul_zero, sub_zero]

lemma debt_price (hd : Decent c b) (D : Support (More n)) (U : Pane n)
    (hf : D ⊆ flags b.threshold U) : (D.card : ℝ) * gain b ≤ tagEnergy c b b D U := by
  have he : D ⊆ flags b.threshold (echo U) := by rw [Beau.flags_l]; exact hf
  rw [debt_same]
  linarith [charge_price c b hd U D hf, charge_price c b hd (echo U) D he]

/-- Exact complex hard payload at the fixed-collar endpoint. On nonzero
support the repaired raw state is the same by absolute threshold choice. -/
def hardPayload (collar : SU.E → ℝ) (z : ℂ) (D : Support (More n)) (U : Pane n) : ℂ :=
  if D ⊆ flags b.threshold U then
    (collarProduct collar D U : ℂ) * Complex.exp (-z * (tagEnergy c b b D U : ℂ))
  else 0

lemma hardPayload_price (collar : SU.E → ℝ) (hc : ∀ u, 0 ≤ collar u ∧ collar u ≤ 1)
    (hd : Decent c b) (z : ℂ) (hz : 0 ≤ z.re) (σ : ℝ)
    (hs : σ ≤ z.re * gain b) (D : Support (More n)) (U : Pane n) :
    ‖hardPayload b c collar z D U‖ ≤ offer σ D := by
  unfold hardPayload offer
  split
  next hD =>
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (collarProduct_nonneg collar (fun u => (hc u).1) D U)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (collarProduct_le_one collar hc D U)).trans ?_
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Real.exp_le_exp]
    have hb : 0 ≤ (D.card : ℝ) := by positivity
    have hcharge := mul_le_mul_of_nonneg_left (debt_price b c hd D U hD) hz
    have hσ := mul_le_mul_of_nonneg_right hs hb
    nlinarith
  rw [norm_zero]
  positivity

/-- Actual typed force entry, with anchor averaging identical to the native
registry. Real and imaginary parts are taken only after defining the complex
coefficient, and no cutoff inverse occurs. -/
def forceEntry (collar : SU.E → ℝ) (z : ℂ) (A : ℂ →L[ℝ] ℝ) : ForceBudget n :=
  fun i U => if Used b i then
    moldV n (((patch i).card : ℝ)⁻¹ * A (hardPayload b c collar z (marks i) U.1))
  else 0

/-- For the fixed endpoint all gauge derivatives on owned cutoff factors
and hard debt are frozen by openG. A direct scalar regular array completes the
startup using the sixth-order residual; that receiver remains separate. -/
lemma hardPayload_frozen (collar : SU.E → ℝ) (hd : Decent c b) (hr : 12 ≤ b.B)
    (z : ℂ) (D : Support (More n)) (U : Pane n) (v : tangD n) :
    hardPayload b c collar z D (increment U (openG b D v)) = hardPayload b c collar z D U := by
  have h := frozen b U D v
  have hD : D ⊆ tiles b D := subset_region (widen b) D
  have he := energy_reads c b b D hd hr U _ h
  have hc := collarProduct_local collar D U _ (agrees_mono h hD)
  have hf := flags_agree b.threshold U (increment U (openG b D v)) D (agrees_mono h (tails b D hr))
  unfold hardPayload
  simp only [← inter_eq_left] at hf ⊢
  rw [← hf, ← hc, ← he]

/-- Full packet scalar is read only in its actual typed widened support. -/
lemma hardPayload_local (collar : SU.E → ℝ) (hd : Decent c b) (hr : 12 ≤ b.B)
    (z : ℂ) (D : Support (More n)) : LocalOn (tiles b D) (hardPayload b c collar z D : Pane n → ℂ) := by
  intro U V h
  have hD : D ⊆ tiles b D := subset_region (widen b) D
  have hc := collarProduct_local collar D U V (agrees_mono h hD)
  have he := energy_reads c b b D hd hr U V h
  have hf := flags_agree b.threshold U V D (agrees_mono h (tails b D hr))
  unfold hardPayload
  simp only [← inter_eq_left] at hf ⊢
  rw [hf, hc, he]

lemma collarProduct_gauge (collar : SU.E → ℝ)
    (hc : ∀ g u, collar (g*u*g⁻¹) = collar u)
    (D : Support (More n)) (U : Pane n) (g : Seat n → SU.E) :
    collarProduct collar D (gauge g U) = collarProduct collar D U := by
  unfold collarProduct
  apply Finset.prod_congr rfl
  intro p _
  rw [face_gauge, hc]

lemma hardPayload_gauge (collar : SU.E → ℝ)
    (hc : ∀ g u, collar (g*u*g⁻¹) = collar u) (z : ℂ)
    (D : Support (More n)) (U : Pane n) (g : Seat n → SU.E) :
    hardPayload b c collar z D (gauge g U) = hardPayload b c collar z D U := by
  unfold hardPayload
  rw [gauge_flags, collarProduct_gauge collar hc, energy_gauge]

lemma collarProduct_measurable (collar : SU.E → ℝ) (hc : Measurable collar)
    (D : Support (More n)) : Measurable (collarProduct collar D : Pane n → ℝ) := by
  unfold collarProduct
  exact Finset.measurable_fun_prod _ (fun p _ => hc.comp (by unfold faceValue; fun_prop))

lemma hardPayload_measurable (collar : SU.E → ℝ) (hc : Measurable collar)
    (z : ℂ) (D : Support (More n)) : Measurable (hardPayload b c collar z D : Pane n → ℂ) := by
  unfold hardPayload
  have hd : MeasurableSet {U : Pane n | D ⊆ flags b.threshold U} := by
    rw [show {U : Pane n | D ⊆ flags b.threshold U} = ⋂ i : D, {U : Pane n | ↑i ∈ flags b.threshold U} from by ext U; simp [Finset.subset_iff]]
    exact MeasurableSet.iInter (fun i => (flags_open ..).measurableSet)
  exact Measurable.ite hd ((Complex.measurable_ofReal.comp (collarProduct_measurable collar hc D)).mul
    (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp (energy_measurable c b b D))))) measurable_const

/-- Projection onto the real or imaginary component is nonexpanding. The
payload bound feeds precisely the existing quote, including cardinality. -/
lemma forceEntry_shape (collar : SU.E → ℝ)
    (hc : ∀ u, 0 ≤ collar u ∧ collar u ≤ 1)
    (hg : ∀ g u, collar (g*u*g⁻¹) = collar u) (hm : Measurable collar)
    (hd : Decent c b) (hr : 12 ≤ b.B) (z : ℂ) (hz : 0 ≤ z.re) (σ w : ℝ)
    (hs : σ ≤ z.re * gain b) (A : ℂ →L[ℝ] ℝ) (ha : ∀ z, |A z| ≤ ‖z‖) (i : Force n) :
    ForceB b i (forceEntry b c collar z A i) w (quote b i σ) := by
  classical
  by_cases hi : Used b i
  · let D := marks i
    let X := tiles b D
    let v := offer σ D
    let k : ℝ := (X.card : ℝ)⁻¹
    let f (U : Pane n) := k * A (hardPayload b c collar z D U)
    have hf : ∀ U : Orbit n, forceEntry b c collar z A i U = moldV n (f U.1) := by
      intro U
      simp only [forceEntry, if_pos hi, hi.2]; rfl
    have hk : 0 ≤ k := by unfold k; positivity
    have hb : ∀ U : Pane n, |f U| ≤ k*v := by
      intro U
      unfold f
      rw [abs_mul, abs_of_nonneg hk]
      exact mul_le_mul_of_nonneg_left ((ha _).trans (hardPayload_price b c collar hc hd z hz σ D U)) hk
    have hloc : LocalOn X f := fun U V h => congrArg (fun q => k * A q) (hardPayload_local b c collar hd hr z D U V h)
    have hfreeze (U : Pane n) (u : tangD n) : f (increment U (openG b D u)) = f U :=
      congrArg (fun q => k * A q) (hardPayload_frozen b c collar hd hr z D U u)
    have hmE : Measurable (forceEntry b c collar z A i) := by
      rw [show forceEntry b c collar z A i = fun U => moldV n (f U.1) from funext hf]
      exact (moldV n).continuous.measurable.comp ((Measurable.mul measurable_const (A.continuous.measurable.comp (hardPayload_measurable b c collar hm z D))).comp measurable_fst)
    refine { values := ?_, fitted := ?_, flagsV := ?_, measureV := hmE, protect := ?_, gaugeV := ?_, numberV := ?_, costP := ?_ }
    · intro U V τ ν h _
      rw [hf,hf]
      exact congrArg (moldV n) (hloc U V (by rw [← hi.2]; exact h))
    · intro U; rw [hf,mon_v]; exact Flour.grainE.smul _
    · intro h; exact False.elim (h (by rw [hi.2]; exact tails b D hr))
    · intro U h
      by_contra bad
      apply h
      rw [hf]
      simp [f,hardPayload,if_neg bad]
    · intro U τ g
      rw [hf,hf]
      unfold f
      rw [hardPayload_gauge b c collar hg]
      change _ = paintR false false _ (_ • (1:Cipher n))
      rw [map_smul,map_one]; rfl
    · intro U; rw [hf]; exact Neutral.one.rsmul _
    · refine ⟨fun q => if q=∅ then k*v else 0, fun q => ?_, fun U _ q => ?_, ?_⟩
      · split <;> positivity
      · simp_rw [hf, crumbs, hfreeze]
        by_cases hq : q = ∅
        · rw [if_pos hq]; apply Prism.hail
          simpa [Complex.norm_real, Real.norm_eq_abs] using hb U.1
        · rw [if_neg hq]; exact Vale.sign_nil ..
      simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
      rw [quote, if_pos hi, hi.2]
      simp [Scree.tariff,Scree.endL,k,X,v]
  · rw [show forceEntry b c collar z A i = 0 from funext fun U => if_neg hi]
    rw [quote,if_neg hi]
    exact Vale.rinsed ..


/-- The exact cutoff product is reindexed on complete plaquette supports,
not on anchor choices, under the actual signed lattice sweep. -/
lemma collarProduct_pull (collar : SU.E → ℝ)
    (hi : ∀ u, collar u⁻¹ = collar u)
    (hg : ∀ g u, collar (g*u*g⁻¹) = collar u)
    (D : Support (More n)) (U : Pane n) (s : Signed) (t : Seat n) :
    collarProduct collar D (pull s t U) =
      collarProduct collar (D.image (affine s t)) U := by
  classical
  unfold collarProduct
  simp only [Finset.prod_filter]
  let e := Equiv.ofBijective (Face.send s t)
    ⟨Face.injective_send s t, Finite.injective_iff_surjective.mp (Face.injective_send s t)⟩
  rw [← Equiv.prod_comp e (fun p : Cell (More n) =>
    if touched p ⊆ D.image (affine s t) then collar (faceValue U p) else 1)]
  refine Finset.prod_congr rfl fun p _ => ?_
  change (if touched p ⊆ D then collar (faceValue (pull s t U) p) else 1) =
    (if touched (Face.send s t p) ⊆ D.image (affine s t)
      then collar (faceValue U (Face.send s t p)) else 1)
  have h : Injective (affine s t) :=
    fun x y h => s.act_injective (add_right_cancel h)
  have hh : touched (Face.send s t p) ⊆ D.image (affine s t) ↔ touched p ⊆ D := by
    rw [Work.H03.touched_send, Finset.image_subset_image_iff h]
  by_cases hp : touched p ⊆ D
  · rw [if_pos hp,if_pos (hh.mpr hp),Face.send_price U p s t collar hi (fun u g => hg g u)]
  · rw [if_neg hp,if_neg (mt hh.mp hp)]

lemma collarProduct_echo (collar : SU.E → ℝ)
    (he : ∀ u, collar (qG u) = collar u)
    (D : Support (More n)) (U : Pane n) :
    collarProduct collar D (echo U) = collarProduct collar D U := by
  unfold collarProduct
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [faceValue, Reef.echo_t, he]

/-- Exact Sweep covariance for both real scalar components of the
fixed-collar hard payload. This discharges the provisional hturn
argument in the first candidate. -/
lemma forceEntry_turn (collar : SU.E → ℝ)
    (hi : ∀ u, collar u⁻¹ = collar u)
    (hg : ∀ g u, collar (g*u*g⁻¹) = collar u)
    (he : ∀ u, collar (qG u) = collar u)
    (z : ℂ) (A : ℂ →L[ℝ] ℝ)
    (s : Sweep n) (M) (hs : JetS s.s s.charge (detX s.s) M)
    (i : Force n) (V : Pane n) (τ : Ids n) :
    forceEntry b c collar z A (moveForce s i) (flashA s V,bun s τ) =
      paintR s.charge (detX s.s) (prepU (castX s) M (xtra s.charge) n)
        (forceEntry b c collar z A i (V,τ)) := by
  let t := (boxA s).symm.toEmbedding
  let T := ((assembly n).embed s.b)
  let D := marks i
  let X := patch i
  have hp : tiles b (D.map t) = (tiles b D).map t := by
    rw [tiles_spec,tiles_spec,show t=(boxA s⁻¹).toEmbedding from rfl,paysT]
  have ht (W : Support (More n)) : W.map (boxA s).toEmbedding = W.image (affine s.s T) := by
    rw [map_eq_image]; rfl
  have hu : (D.map t).image (affine s.s T) = D := by
    rw [←ht]; ext; simp [t]
  let D' := D.map t
  have hused : Used b (moveForce s i) ↔ Used b i := by
    unfold Used
    change Ac.Spark _ D' ∧ X.map t = tiles b D' ↔ _
    rw [show tiles b D' = _ from hp,Finset.map_inj,←spark_transport _ D' s.s T,show D'.image _ = _ from hu]
  have hflags : D' ⊆ flags b.threshold (flashA s V) ↔ D ⊆ flags b.threshold V := by
    unfold D'
    rw [flagsA]
    simp only [t,map_subset_map]
  have hη : tagEnergy c b b D' (flashA s V) = tagEnergy c b b D V := by
    have hv (r : Bool) (W : Pane n) : tagEnergy c b b D' (polarT r ∘ W) = tagEnergy c b b D' W := by
      cases r; rfl; exact energy_echo ..
    rw [revoke,hv,energy_turn]
    exact congrArg (fun y => tagEnergy c b b y V) hu
  have hcut : collarProduct collar D' (flashA s V) = collarProduct collar D V := by
    have hv (r : Bool) (W : Pane n) : collarProduct collar D' (polarT r ∘ W) = collarProduct collar D' W := by
      cases r; rfl; exact collarProduct_echo collar he D' W
    rw [revoke,hv,collarProduct_pull collar hi hg]
    exact congrArg (fun y => collarProduct collar y V) hu
  unfold forceEntry
  by_cases h : Used b i
  · rw [if_pos h,if_pos (hused.mpr h),show patch (moveForce s i)=X.map t from rfl,card_map]
    change moldV n ((#X : ℝ)⁻¹ * A (hardPayload b c collar z D' (flashA s V))) =
      paintR _ _ _ ((_ * A (hardPayload b c collar z D V)) • (1 : Cipher n))
    unfold hardPayload
    by_cases hf : D ⊆ flags b.threshold V
    · rw [if_pos (hflags.mpr hf),if_pos hf,hη,hcut,map_smul,map_one]
      rfl
    · rw [if_neg (mt hflags.mp hf),if_neg hf,map_smul,map_one]
      rfl
  rw [if_neg (mt hused.mp h),if_neg h,map_zero]


/-- The general scalar PressB receiver, as in Taxi.Visa.wantV, but with
an arbitrary actual cylindrical scalar and its paid Signs certificate.
The sole charged crumb is the empty one. -/
lemma scalar_press (X : Hub n) (F : Pane n → ℝ) (h v : ℝ)
    (g : b.Regular X.val.2 F)
    (w : ∀ U, pingS b.threshold X.val.2 U →
      Signs b X.val.1 ((Complex.ofRealCLM ∘ F) ∘ increment U) v) :
    PressB b X (moldV n ∘ F) h v := by
  let L := moldV n
  have ht : 0 ≤ v := (w 1 (ping_f b X.val.2)).grade
  refine ⟨fun i j p => congrArg L (g.sites _ _ p),fun i=>?_,
    L.continuous.measurable.comp g.borel,fun i v'=>?_,
    fun i=>Neutral.one.rsmul _,Pi.single ∅ v,fun i=>?_,fun i z j=>?_,?_⟩
  · change Flour (camp X.val.2) (moldV n (F i)).val
    rw [mon_v]
    exact Flour.grainE.smul _
  · change L (F _) = _
    rw [show F _ = F i from g.symmetry v' i]
    change _ = paintR false false (tradew n v') (F i • 1)
    unfold L
    rw [map_smul,map_one]
  · rw [Pi.single_apply]; split_ifs; exact ht; exact le_rfl
  · by_cases t:j=∅
    · subst j
      rw [Pi.single_eq_same]
      refine Prism.mint (w i z) (Eventually.of_forall fun x=>?_)
      change (_:ℂ)=Pastry.pane (moldV n (F _))
      rw [mon_v,hullB]; rfl
    · rw [Pi.single_eq_of_ne t]
      refine Prism.mint (Prism.hail (v:=(0:ℝ)) (show ‖(0:ℂ)‖≤0 by rw [norm_zero])) (Eventually.of_forall fun y=>?_)
      change (0:ℂ)=crumb (L (F _)).val j
      unfold L; rw [mon_v]
      change _=(((_ : ℝ):ℂ) • (1:FC (Dwell n))) j ∅
      simp [t]
  apply le_of_eq
  simp [Pi.single_apply,Scree.tariff,endL,mul_ite]

/-- Use the actual orientation estimate for the sixth-order residual,
rather than inserting an externally given PressB hypothesis. -/
lemma scalar_press_of_supBounds (X : Hub n) (F : Pane n → ℝ) (h C S : ℝ)
    (o : OriK b.order S) (g : b.Regular X.val.2 F)
    (i : b.supBounds X.val.1 X.val.2 F C) :
    PressB b X (moldV n ∘ F) h (S*C) :=
  scalar_press b X F h (S*C) g (o n b X.val.2 X.val.1 F C rfl g i)

/-- The old anchor-summed `TagRoom` explicitly prices the widened support.
This theorem uses exactly that price, not the narrower scalar-startup count. -/
lemma forceEntry_budget (collar : SU.E → ℝ) (hc : ∀ u, 0 ≤ collar u ∧ collar u ≤ 1)
    (hg : ∀ g u, collar (g*u*g⁻¹) = collar u) (hm : Measurable collar)
    (hd : Decent c b) (hr : 12 ≤ b.B) (z : ℂ) (hz : 0 ≤ z.re) (σ γ w : ℝ)
    (hs : σ ≤ z.re * gain b) (A : ℂ →L[ℝ] ℝ) (ha : ∀ z, |A z| ≤ ‖z‖)
    (hroom : TagRoom b (σ:=σ) (γ:=γ))
    (hi : ∀ u, collar u⁻¹ = collar u)
    (he : ∀ u, collar (qG u) = collar u) :
    Dark Utrue (forceEntry b c collar z A) b w (Real.exp γ - 1) := by
  refine ⟨⟨fun i => quote b i σ, ?_, fun x => TagRoom.earns b hroom x⟩, ?_⟩
  · exact fun i => forceEntry_shape b c collar hc hg hm hd hr z hz σ w hs A ha i
  · intro s _ M hM i V τ _
    exact forceEntry_turn b c collar hi hg he z A s M hM i V τ

end YM.CF.SplitFlag.SoftStart
