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



/-! Candidate exact regular signed-key grouping. The native source
WilsonStartup.Start.raw carries the same signed residual terms but a
different padded address indexing. Group them by their actual Hub, retaining
their original anchor and fine support. No new scalar tariff is assumed. -/
def keyHub (i : Key (More n)) : Hub n := ⟨(i.native,i.skin),i.native_mem⟩
def keyFibre (X : Hub n) : Finset (Key (More n)) :=
  Finset.univ.filter fun i => keyHub i = X

def signedResidual (β : ℝ) (i : Key (More n)) : Pane n → ℝ :=
  (-Start.weight c β) • i.accrual (G:=SU.group)

def regularScalar (β : ℝ) (X : Hub n) : Pane n → ℝ :=
  ∑ i ∈ keyFibre X, signedResidual c β i

def regularEntry (β : ℝ) : RegBudget n :=
  fun X => moldV n ∘ regularScalar c β X

def regularQuote (β A : ℝ) (X : Hub n) : ℝ :=
  ∑ _i ∈ keyFibre X, A*(‖Start.weight c β‖ * Start.item SU.group b)

lemma signedResidual_regular (β : ℝ) (i : Key (More n)) :
    b.Regular (keyHub i).val.2 (signedResidual c β i) := by
  exact Start.times_reg _ (Start.accrual_regular (b:=b) i)

lemma regularScalar_regular (β : ℝ) (X : Hub n) :
    b.Regular X.val.2 (regularScalar c β X) := by
  have hh : ∀ i ∈ keyFibre X, b.Regular X.val.2 (signedResidual c β i) := by
    intro i hi
    have he := (Finset.mem_filter.mp hi).2
    rw [←he]
    exact signedResidual_regular b c β i
  unfold regularScalar
  let s := keyFibre X
  change b.Regular X.val.2 (∑ i ∈ s, signedResidual c β i)
  change ∀ i∈s, b.Regular X.val.2 (signedResidual c β i) at hh
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact Start.zero_reg
  | @insert i s hi ih =>
    rw [sum_insert hi,←sub_neg_eq_add,←zero_sub (∑ i∈s,signedResidual c β i)]
    exact AnalyticBridge.VerifiedReset.reg_sub (hh i (by simp))
      (AnalyticBridge.VerifiedReset.reg_sub Start.zero_reg
        (ih (fun j hj=>hh j (mem_insert_of_mem hj))))

lemma signedResidual_signs (β A : ℝ) (o : OriK b.order A)
    (ht : b.threshold ≤ Start.threshold SU.group b.order b.power)
    (i : Key (More n)) (U : Pane n)
    (hp : pingS b.threshold (keyHub i).val.2 U) :
    Signs b (keyHub i).val.1
      ((Complex.ofRealCLM ∘ signedResidual c β i) ∘ increment U)
      (A*(‖Start.weight c β‖ * Start.item SU.group b)) := by
  have hb := Start.times_bound (-Start.weight c β)
    (Start.accrual_fit (G:=SU.group) (b:=b) i ht)
  rw [norm_neg] at hb
  exact o n b (keyHub i).val.2 (keyHub i).val.1
    (signedResidual c β i) _ rfl (signedResidual_regular b c β i) hb U hp

lemma regularScalar_signs (β A : ℝ) (o : OriK b.order A)
    (ht : b.threshold ≤ Start.threshold SU.group b.order b.power)
    (X : Hub n) (U : Pane n) (hp : pingS b.threshold X.val.2 U) :
    Signs b X.val.1 ((Complex.ofRealCLM ∘ regularScalar c β X) ∘ increment U)
      (regularQuote b c β A X) := by
  have hh (i : Key (More n)) (hi : i∈keyFibre X) :
      Signs b X.val.1
        ((Complex.ofRealCLM ∘ signedResidual c β i) ∘ increment U)
        (A*(‖Start.weight c β‖ * Start.item SU.group b)) := by
    have he := (Finset.mem_filter.mp hi).2
    rw [←he] at hp ⊢
    exact signedResidual_signs b c β A o ht i U hp
  refine Prism.mint (Prism.haloI (S:=keyFibre X) hh) (Eventually.of_forall fun x=>?_ )
  simp [Function.comp_apply,regularScalar,Finset.sum_apply,map_sum]

lemma regularEntry_paid (β A h : ℝ) (o : OriK b.order A)
    (ht : b.threshold ≤ Start.threshold SU.group b.order b.power)
    (X : Hub n) :
    PressB b X (regularEntry c β X) h (regularQuote b c β A X) :=
  scalar_press b X (regularScalar c β X) h (regularQuote b c β A X)
    (regularScalar_regular b c β X) (regularScalar_signs b c β A o ht X)

lemma signedResidual_smooth (β : ℝ) (i : Key (More n)) :
    ContDiff ℝ ω (signedResidual c β i ∘ increment (1:Pane n)) := by
  unfold signedResidual
  rw [Key.accrual_def]
  exact (residual_smooth i.positive 1).const_smul _

lemma regularScalar_null (β : ℝ) (X : Hub n) :
    regularScalar c β X 1 = 0 ∧
    ∀ x y, logHessian (regularScalar c β X) x y = 0 := by
  constructor
  · simp only [regularScalar,Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _=> (Start.accrual_null (G:=SU.group) i (-Start.weight c β)).1
  · intro x y
    unfold logHessian
    change iteratedFDeriv ℝ 2
        (fun v => ∑ i∈keyFibre X, signedResidual c β i (increment (1:Pane n) v))
        0 ![x,y] = 0
    rw [iteratedFDeriv_fun_sum_apply (fun i _ =>
      ((signedResidual_smooth c β i).of_le (by exact le_top)).contDiffAt)]
    rw [ContinuousMultilinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ =>
      (Start.accrual_null (G:=SU.group) i (-Start.weight c β)).2 x y

lemma regularEntry_ionic (β : ℝ) (L : ℕ) :
    Ionic b L (regularEntry c β) := by
  intro X _ _
  exact Beau.spark_H (regularScalar_regular b c β X)
    (regularScalar_null c β X).1 (fun x y _ _ => (regularScalar_null c β X).2 x y)


lemma regularEntry_identity (β : ℝ) (X : Hub n) : regularEntry c β X 1 = 0 := by
  change moldV n (regularScalar c β X 1) = 0
  rw [(regularScalar_null c β X).1,map_zero]

/-- The native momentum source is exactly zero, not merely bounded, because
the entire scalar array vanishes at the identity. Compare StackL with zero
to use the already-defined linear potions map. -/
lemma regularEntry_warp (β : ℝ) (S0 : Finset (Hub n)) (j : ℕ) (M : Male) :
    Sour.BondL.mintv S0 j M (regularEntry c β) := by
  have he : StackL (regularEntry c β) S0 = StackL (0 : RegBudget n) S0 := by
    unfold StackL
    refine Finset.sum_congr rfl fun i _=>?_
    rw [regularEntry_identity]; rfl
  change Tap.NullW (potions S0 M j (regularEntry c β))
  have hz : potions S0 M j (regularEntry c β) = potions S0 M j (0 : RegBudget n) := by
    change Tap.potion j M (heroP (StackL (regularEntry c β) S0)) =
      Tap.potion j M (heroP (StackL (0 : RegBudget n) S0))
    rw [he]
  rw [hz,map_zero]
  exact ⟨rfl,fun i=>hasDerivAt_const ..⟩

/-- The old signed anchor is transported by the key permutation, while
the Hub on the receiver uses the inverse geometric map. -/
lemma keyHub_turn (s : Sweep n) (X : Hub n) (i : Key (More n)) :
    keyHub i = moveHub s X ↔
      keyHub (Key.perm s.s ((assembly n).embed s.b) i) = X := by
  let t := ((assembly n).embed s.b)
  let e := Key.perm s.s t
  have hinj : Injective (affine s.s t) :=
    fun x y h=>s.s.act_injective (add_right_cancel h)
  have hx := Taxi.chart_p s X
  have h1 : (keyHub (e i)).val.1 = affine s.s t (keyHub i).val.1 := rfl
  have h2 : (keyHub (e i)).val.2 = (keyHub i).val.2.image (affine s.s t) :=
    Key.spun ..
  change keyHub i = moveHub s X ↔ keyHub (e i) = X
  constructor
  · intro h
    apply Subtype.ext
    apply Prod.ext
    · rw [h1,h]; exact hx.1.symm
    · rw [h2,h]; exact hx.2.symm
  · intro h
    apply Subtype.ext
    apply Prod.ext
    · apply hinj
      rw [←h1,h,hx.1]
    · apply Finset.image_injective hinj
      rw [←h2,h,hx.2]

lemma signedResidual_turn (β : ℝ) (s : Sweep n) (i : Key (More n)) (U : Pane n) :
    signedResidual c β i (flashA s U) =
      signedResidual c β (Key.perm s.s ((assembly n).embed s.b) i) U := by
  unfold signedResidual
  simp only [Pi.smul_apply]
  have hv (r : Bool) (V : Pane n) :
      i.accrual (G:=SU.group) (polarT r ∘ V) = i.accrual (G:=SU.group) V := by
    cases r; rfl; exact accrual_echo i V
  rw [revoke,hv]
  unfold Key.accrual
  rw [Key.oriented]

lemma regularScalar_turn (β : ℝ) (s : Sweep n) (X : Hub n) (U : Pane n) :
    regularScalar c β (moveHub s X) (flashA s U) = regularScalar c β X U := by
  classical
  unfold regularScalar keyFibre
  simp only [Finset.sum_apply,Finset.sum_filter]
  let e := Key.perm s.s ((assembly n).embed s.b)
  rw [← Equiv.sum_comp e (fun i : Key (More n) =>
    if keyHub i = X then signedResidual c β i U else 0)]
  refine Finset.sum_congr rfl fun i _=>?_
  have he := keyHub_turn s X i
  by_cases h : keyHub i = moveHub s X
  · rw [if_pos h,if_pos (he.mp h),signedResidual_turn]
  · rw [if_neg h,if_neg (mt he.mpr h)]

lemma regularEntry_turn (β : ℝ) (s : Sweep n) (M) (hs : JetS s.s s.charge (detX s.s) M)
    (X : Hub n) (U : Pane n) :
    regularEntry c β (moveHub s X) (flashA s U) =
      paintR s.charge (detX s.s) (prepU (castX s) M (xtra s.charge) n)
        (regularEntry c β X U) := by
  unfold regularEntry Function.comp_def
  rw [regularScalar_turn]
  change _ = paintR _ _ _ (_ • (1 : Cipher n))
  rw [map_smul,map_one]
  rfl

private theorem grouped_anchor_fee {I H A : Type*} [Fintype I] [Fintype H]
    [DecidableEq H] [DecidableEq A]
    (addr : I → H) (anchor : H → A) (x : A)
    (weight : H → ℝ) (cost : I → ℝ) :
    (∑ h : H, if x=anchor h then
      weight h * (∑ i ∈ univ.filter fun i => addr i=h, cost i) else 0) =
    ∑ i : I, if x=anchor (addr i) then weight (addr i)*cost i else 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun i (_ : i∈(univ : Finset I)) => mem_univ (addr i))]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hh : x=anchor h
  · rw [if_pos hh,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi=>?_
    simp only [(Finset.mem_filter.mp hi).2, hh, if_true]
  · rw [if_neg hh]
    symm
    exact Finset.sum_eq_zero fun i hi=> by simp only [(Finset.mem_filter.mp hi).2,hh,if_false]


/-- Regrouping changes neither the old support exponential nor the
anchor accounting. The only new scalar factor is A from Taxi.OriK. -/
lemma regularQuote_mass (β A : ℝ) (x : Seat n) :
    (∑ X : Hub n, if x=X.val.1 then b.mass X.val.2 (regularQuote b c β A X) else 0) =
    A * ∑ i : Key (More n), if i.native=x then
       b.mass i.skin (‖Start.weight c β‖ * Start.item SU.group b) else 0 := by
  classical
  let q := ‖Start.weight c β‖ * Start.item SU.group b
  unfold regularQuote keyFibre BudgetPoint.mass
  rw [grouped_anchor_fee keyHub (fun X : Hub n=>X.val.1) x
    (fun X=>Real.exp (b.supportExponent * coverNumber b.B X.val.2)) (fun _=>A*q)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  change (if x=i.native then _ else 0) = _
  by_cases h : i.native=x
  · rw [if_pos h.symm,if_pos h]; ring
  · rw [if_neg (Ne.symm h),if_neg h,mul_zero]

lemma regularQuote_bound (β A y δ : ℝ) (hA : 0 ≤ A)
    (hc : c.direct ≤ 1) (hy : ‖β‖≤y)
    (hδ : A*Start.book SU.group b y ≤ δ) (x : Seat n) :
    (∑ X : Hub n, if x=X.val.1 then b.mass X.val.2 (regularQuote b c β A X) else 0) ≤ δ := by
  rw [regularQuote_mass]
  apply (mul_le_mul_of_nonneg_left ?_ hA).trans hδ
  have hs := Start.sum_items (G:=SU.group) (b:=b) (c:=c) (β:=β) x hy hc
  rw [Fintype.sum_sum_type] at hs
  simpa [Start.eInfo,Key.addrE,BudgetPoint.mass] using hs

lemma regularEntry_inc (β A y δ h : ℝ) (hA : 0 ≤ A)
    (o : OriK b.order A)
    (ht : b.threshold ≤ Start.threshold SU.group b.order b.power)
    (hc : c.direct ≤ 1) (hy : ‖β‖≤y) (hδ : A*Start.book SU.group b y ≤ δ) :
    IncX Utrue (regularEntry c β) b h δ := by
  refine ⟨⟨regularQuote b c β A,fun X=>regularEntry_paid b c β A h o ht X,
    fun x=>regularQuote_bound b c β A y δ hA hc hy hδ x⟩,?_⟩
  intro s _ M hM X U
  exact regularEntry_turn c β s M hM X U


/-- Actual complex pair of scalar startup arrays, with real and imaginary
components taken only after their shared complex coefficients. -/
def fixedStart (collar : SU.E → ℝ) (z : ℂ) : Pair (Corr n) :=
  ((regularEntry c z.re,forceEntry b c collar z Complex.reCLM),
    (regularEntry c z.im,forceEntry b c collar z Complex.imCLM))

lemma fixedComponent_paid (collar : SU.E → ℝ)
    (hc : ∀ u, 0 ≤ collar u ∧ collar u ≤ 1)
    (hg : ∀ g u, collar (g*u*g⁻¹) = collar u) (hm : Measurable collar)
    (hi : ∀ u, collar u⁻¹ = collar u) (he : ∀ u, collar (qG u) = collar u)
    (hd : Decent c b) (hr : 12 ≤ b.B) (z : ℂ) (hz : 0 ≤ z.re)
    (σ γ A y h δ : ℝ) (hA : 0 ≤ A) (o : OriK b.order A)
    (ht : b.threshold ≤ Start.threshold SU.group b.order b.power)
    (hc' : c.direct ≤ 1) (hδ : A*Start.book SU.group b y ≤ δ)
    (hs : σ ≤ z.re * gain b) (hroom : TagRoom b (σ:=σ) (γ:=γ))
    (hhard : Real.exp γ-1 ≤ δ)
    (P : ℂ →L[ℝ] ℝ) (hP : ∀ v, |P v| ≤ ‖v‖) (hy : ‖P z‖ ≤ y)
    (I : Interest n) (j L : ℕ) :
    Charged b I j L h δ (regularEntry c (P z),forceEntry b c collar z P) := by
  refine ⟨⟨?_,?_⟩,regularEntry_ionic b c (P z) L,
    regularEntry_warp c (P z) (treeΘ b L) j I.M⟩
  · exact regularEntry_inc b c (P z) A y δ h hA o ht hc' hy hδ
  · exact upgradeD _ _ (forceEntry_budget b c collar hc hg hm hd hr z hz σ γ h hs P hP hroom hi he) hhard

lemma fixedStart_real (collar : SU.E → ℝ) (β : ℝ) :
    (fixedStart b c collar (β:ℂ)).2 = 0 := by
  refine Prod.ext ?_ ?_
  · funext X U
    change moldV n (regularScalar c 0 X U) = 0
    simp [regularScalar,signedResidual,Start.weight]
  · funext i U
    change forceEntry b c collar (β:ℂ) Complex.imCLM i U = 0
    unfold forceEntry
    split
    · unfold hardPayload
      split
      · rw [← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_exp,
          ← Complex.ofReal_mul,show ∀ a:ℝ,Complex.imCLM (a:ℂ)=0 from fun _=>rfl,
          mul_zero,map_zero]
      · rw [map_zero,mul_zero,map_zero]
    · rfl

/-! Complex-analytic film: mirror the native Retag.Arrival.top_holo proof.
A real/imaginary component itself is not a holomorphic function. -/
lemma scalar_pair_holo (Z : Set ℂ) (G : ℂ → ℂ)
    (hZ : IsOpen Z) (hg : DifferentiableOn ℂ G Z) :
    Holo Z (fun z=> (moldV n (G z).re,moldV n (G z).im)) := by
  change Holo Z (fun z=> ((G z).re • (1:Cipher n),(G z).im • (1:Cipher n)))
  dsimp only [Holo,Pair.plus,Pair.minus]
  simp_rw [←Complex.coe_smul,smul_smul,←add_smul,←sub_smul]
  simp_rw [mul_comm Complex.I,Complex.re_add_im]
  constructor
  · exact hg.smul (differentiableOn_const _)
  have hp : DifferentiableOn ℂ (starRingEnd ℂ ∘ G ∘ starRingEnd ℂ) ((starRingEnd ℂ) ⁻¹' Z) :=
    fun z hz=> (differentiableAt_conj_conj_iff.mpr ((hg _ hz).differentiableAt (hZ.mem_nhds hz))).differentiableWithinAt
  apply (hp.smul (differentiableOn_const (1:Cipher n))).congr
  intro y _
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

lemma regularScalar_linear (β : ℝ) (X : Hub n) (U : Pane n) :
    regularScalar c β X U = β * regularScalar c 1 X U := by
  unfold regularScalar signedResidual Start.weight
  rw [Finset.sum_apply,Finset.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

lemma fixedStart_film (collar : SU.E → ℝ) (Z : Set ℂ) (f : ℂ → ℂ)
    (hZ : IsOpen Z) (hf : DifferentiableOn ℂ f Z) :
    HoloCorr Z (fixedStart b c collar ∘ f) := by
  constructor
  · intro X U
    let G (z:ℂ) := f z * (regularScalar c 1 X U:ℂ)
    have hG : DifferentiableOn ℂ G Z := hf.mul (differentiableOn_const _)
    have H := scalar_pair_holo (n:=n) Z G hZ hG
    change Holo Z (fun z=> (regularEntry c (f z).re X U,regularEntry c (f z).im X U))
    unfold regularEntry Function.comp_def
    simp_rw [regularScalar_linear]
    convert H using 1
    funext z
    unfold G
    simp [Complex.mul_re,Complex.mul_im]
  · intro i U
    let G (z:ℂ) := ((#(patch i):ℝ)⁻¹:ℂ) *
        (if Used b i then hardPayload b c collar (f z) (marks i) U.1 else 0)
    have hG₀ : DifferentiableOn ℂ
        (fun z=> if Used b i then hardPayload b c collar (f z) (marks i) U.1 else 0) Z := by
      split
      · unfold hardPayload
        split
        · exact (differentiableOn_const _).mul ((hf.neg.mul (differentiableOn_const _)).cexp)
        · exact differentiableOn_const _
      · exact differentiableOn_const _
    have hG : DifferentiableOn ℂ G Z := hG₀.const_mul _
    have H := scalar_pair_holo (n:=n) Z G hZ hG
    change Holo Z (fun z=> (forceEntry b c collar (f z) Complex.reCLM i U,
      forceEntry b c collar (f z) Complex.imCLM i U))
    convert H using 1
    funext z
    unfold G forceEntry
    split
    · simp [Complex.mul_re,Complex.mul_im]
    · simp

end YM.CF.SplitFlag.SoftStart
