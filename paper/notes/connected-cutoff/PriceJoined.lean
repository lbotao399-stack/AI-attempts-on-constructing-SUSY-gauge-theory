import PriceScalar
import PriceSigned
import YM.CF.Rue.River
import PriceOrbit
import Fourth
import YM.CF.Vale.Sail
import PriceLive
import PriceChoices
import PriceStack
import PriceLoan
import PriceEval
import YM.CF.Reef.Aqua
import HardAction
import Plateau
import CoreMatch
import HiddenRadius
import RoofMark
import OrbitVacuum
import YM.CF.Vale.Honor
import OrbitEnvelope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import MeshPath
import MassLaw

/-! # The full smooth Wilson launch in the native fermion algebra

* `price_all_small` controls both native activity norms at the same cutoff.
* `price_physical` reads every tame mark in the initial density.
* `price_fixed` specializes to an auxiliary flat cutoff with zero shift.
* `matchedShift_lower` separates this choice from positive type.
* `priceDown_expectation` and `price_joint_limit` use the actual linear steps.

The cutoff, the running wall and the smoothing radius have separate roles.
The coupled flow of effective interactions is left open.
-/

section
/-! ## The regular Wilson correction at the finite Scree addresses -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 24000

namespace Paper.Occupied
open YM YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open YM.CF YM.CF.Cube YM.CF.Skye YM.CF.Scree YM.CF.Tulip
open scoped Classical Matrix.Norms.L2Operator ContDiff BigOperators
attribute [local instance] opCStarAlgebra
noncomputable section

variable {n : Side}

def priceHub (j : Key (More n)) : Scree.Hub n :=
  ⟨(j.native, j.skin), j.native_mem⟩

def priceInk (f : ℝ → ℝ) (c : ℝ) (X : Scree.Hub n) (V : Pane n) : Cipher n :=
  ∑ j : Key (More n), if priceHub (n:=n) j = X then
    priceScalar n (share * priceCorrection SU.group f c j.positive V) else 0

/-- All signed keys sharing an address have exactly the same health test. -/
theorem numbE_priceInk (f : ℝ → ℝ) (c : ℝ) (a : BudgetPoint) (V : Pane n)
    (hV : Rue.FleetS a.threshold V) (X : Scree.Hub n) :
    numbE a.threshold X.val.2 (priceInk f c X) V =
      ∑ j : Key (More n), if priceHub (n:=n) j = X then
        priceScalar n (share * RG.masked a.threshold j.skin
          (priceCorrection SU.group f c j.positive) V) else 0 := by
  have hiff := Rue.shoreK a.threshold V hV X.val.2
  unfold numbE
  by_cases h : Healthy a.threshold X.val.2 V
  · rw [Set.indicator_of_mem (show V ∈ {U | pingS a.threshold X.val.2 U} from hiff.mp h)]
    unfold priceInk
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : priceHub (n:=n) j = X
    · subst X
      have hjh : Healthy a.threshold j.skin V := h
      rw [RG.masked_eq _ _ _ _ hjh]
    · rw [if_neg hj,if_neg hj]
  · rw [Set.indicator_of_notMem (show V ∉ {U | pingS a.threshold X.val.2 U}
      from mt hiff.mpr h)]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : priceHub (n:=n) j = X
    · subst X
      have hjh : ¬Healthy a.threshold j.skin V := h
      rw [if_pos rfl,RG.masked_ne _ _ _ _ hjh,mul_zero,map_zero]
    · exact if_neg hj

/-- The sign is reversed because the additive sheet enters the action with a minus. -/
theorem exponentL_priceInk (f : ℝ → ℝ) (c : ℝ) (a : BudgetPoint) (V : Pane n)
    (hV : Rue.FleetS a.threshold V) :
    exponentL a (priceInk (n:=n) f c) V =
      priceScalar n (-(priceSheet SU.group (More n) f c).additive a V) := by
  rw [exponentL,priceSheet_additive,neg_mul,neg_neg,Finset.mul_sum,map_sum]
  simp_rw [numbE_priceInk f c a V hV]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by simp

theorem priceInk_scalar (f : ℝ → ℝ) (c : ℝ) (X : Scree.Hub n) (V : Pane n) :
    priceInk f c X V = priceScalar n
      (∑ j ∈ Finset.univ.filter (fun j : Key (More n) => priceHub (n:=n) j = X),
        share * priceCorrection SU.group f c j.positive V) := by
  rw [priceInk,map_sum,Finset.sum_filter]

theorem priceInk_pane (f : ℝ → ℝ) (c : ℝ) (X : Scree.Hub n) (V : Pane n) :
    Pastry.pane (priceInk f c X V) =
      ∑ j ∈ Finset.univ.filter (fun j : Key (More n) => priceHub (n:=n) j = X),
        ((share * priceCorrection SU.group f c j.positive V : ℝ) : ℂ) := by
  rw [priceInk_scalar,priceScalar_hollow,Pastry.hullB,Complex.ofReal_sum]

/-- The two-fermion coefficient vanishes at each address before Fourier summation. -/
theorem priceInk_theme (f : ℝ → ℝ) (c : ℝ) (X : Scree.Hub n) :
    Scree.theme (priceInk f c) X = 0 := by
  have hm (Y : Scree.Hub n) (i j : Single n) :
      motP (priceInk f c) Y i j = 0 := by
    simp only [motP,priceInk_scalar,priceScalar_crumb]
    simp
  have hi : insp (priceInk f c) X = 0 := by
    ext i j
    simp [insp,hm]
  have hr (v : Site n) : rebate (priceInk f c) X v = 0 := by
    ext i j
    simp [rebate,hi]
  funext p
  simp [Scree.theme,hr]

theorem priceInk_hessian (a : BudgetPoint) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : f 0 = 0) (hf1 : _root_.deriv f 0 = 0) (c : ℝ) (X : Scree.Hub n) :
    iteratedFDeriv ℝ 2 (fun z : tangD n =>
      Pastry.pane (priceInk f c X (increment 1 z))) 0 = 0 := by
  let S := Finset.univ.filter (fun j : Key (More n) => priceHub (n:=n) j = X)
  let A (j : Key (More n)) : tangD n → ℝ :=
    priceCorrection SU.group f c j.positive ∘ increment (1 : Pane n)
  let B (j : Key (More n)) := Complex.ofRealCLM ∘ (fun y => share • A j y)
  have hs (j : Key (More n)) : ContDiffAt ℝ (↑(2:ℕ) : WithTop ℕ∞) (A j) 0 := by
    have hr := priceCorrection_regular SU.group hf j.positive a c
    have h0 : Healthy a.threshold (touched j.positive) (1 : Pane n) := ping_le (ping_f a _)
    exact (hr.smooth _ h0).of_le (Nat.cast_le.mpr ((by decide : 2 ≤ 6).trans a.order_ge))
  have hb (j : Key (More n)) : ContDiffAt ℝ (↑(2:ℕ) : WithTop ℕ∞) (B j) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0 ((hs j).const_smul share)
  have hz (j : Key (More n)) : iteratedFDeriv ℝ 2 (B j) 0 = 0 := by
    have hj : iteratedFDeriv ℝ 2 (A j) 0 = 0 :=
      priceCorrection_flat SU.group hf hf0 hf1 j.positive c 2 (by decide)
    unfold B
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left ((hs j).const_smul share)
      (i:=2) le_rfl,iteratedFDeriv_const_smul_apply' (hs j),hj,smul_zero]
    ext1 v
    exact map_zero Complex.ofRealCLM
  have hp : (fun z : tangD n => Pastry.pane (priceInk f c X (increment 1 z))) =
      (fun z => ∑ j ∈ S, B j z) :=
    funext fun z => priceInk_pane f c X (increment 1 z)
  rw [hp,iteratedFDeriv_fun_sum_apply (f:=B) (u:=S) (fun j _ => hb j)]
  simp only [hz,Finset.sum_const_zero]

theorem priceInk_standard (n : Side) (a : BudgetPoint) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : f 0 = 0) (hf1 : _root_.deriv f 0 = 0) (c : ℝ) (j : ℕ) (M : Tulip.Male) :
    Scree.Standard a (priceInk (n:=n) f c) j M := by
  refine ⟨fun X => ?_,fun X _ x y _ _ => ?_,fun X _ => ?_⟩
  · simp [priceInk_pane,priceCorrection,priceFace,face_one,hf0,residual_one]
  · rw [priceInk_hessian a hf hf0 hf1 c X]; rfl
  · rw [priceInk_theme]
    have hzero : Tap.potion j M 0 = 0 := by funext p; simp [Tap.potion]
    rw [hzero]
    refine ⟨⟨?_,fun _ _ _ => Commute.zero_left _,fun _ => differentiableAt_const _⟩,
      ⟨rfl,fun _ => hasDerivAt_const _ _⟩⟩
    intro s b U h p hp
    simp [Scroll.win_z,Thera.jazz]

end
end Paper.Occupied
end

section
/-! ## Covariance of the scalar regular interaction under every sweep

The signed face permutation relabels the sum in the reverse direction
to the hub motion. Charge conjugation preserves both the squared chord
and the SU(2) surplus. -/

set_option autoImplicit false
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
noncomputable section
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.WilsonStartup ConnectedCutoff
open YM.CF.Cube YM.CF.Spire YM.CF.Skye YM.CF.Scree YM.CF.Tulip
open scoped Matrix.Norms.L2Operator Classical
attribute [local instance] opCStarAlgebra

variable {n : Side}

theorem priceCorrection_polar (f : ℝ → ℝ) (c : ℝ) (b : Bool)
    (p : WilsonStartup.Cell n) (V : Config SU.group n) :
    priceCorrection SU.group f c p (polarT b ∘ V) = priceCorrection SU.group f c p V := by
  cases b with
  | false => rfl
  | true =>
    change priceCorrection SU.group f c p (Reef.echo V) = _
    simp only [priceCorrection,Pi.sub_apply,Pi.smul_apply,priceFace,WilsonStartup.residual,
      su2_surplus,faceValue,Reef.echo_t,Reef.cool,Reef.cold]

private theorem price_moveHub_injective (s : Sweep n) : Function.Injective (moveHub s) := by
  intro X Y h
  have he := congrArg Subtype.val h
  exact Subtype.ext (Prod.ext ((boxA s).symm.injective (congrArg Prod.fst he))
    (Finset.map_injective (boxA s).symm.toEmbedding (congrArg Prod.snd he)))

theorem priceHub_move (s : Sweep n) (j : Key (More n)) :
    moveHub s (priceHub (n:=n) (Key.perm s.s ((assembly n).embed s.b) j)) =
      priceHub (n:=n) j := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · change (boxA s).symm (affine s.s ((assembly n).embed s.b) j.native) = j.native
    rw [← sitA s,Equiv.symm_apply_apply]
  · change (Key.perm s.s ((assembly n).embed s.b) j).skin.map (boxA s).symm.toEmbedding =
      j.skin
    have he : (boxA s).symm.toEmbedding ∘ affine s.s ((assembly n).embed s.b) = id := by
      funext x
      change (boxA s).symm (affine s.s ((assembly n).embed s.b) x) = x
      rw [← sitA s,Equiv.symm_apply_apply]
    rw [Key.spun,Finset.map_eq_image,Finset.image_image,he,Finset.image_id]

theorem priceInk_sym (f : ℝ → ℝ) (c : ℝ) (s : Sweep n) (X : Scree.Hub n) (V : Pane n) :
    priceInk f c (moveHub s X) (flashA s V) = priceInk f c X V := by
  unfold priceInk
  refine Finset.sum_equiv (Key.perm s.s ((assembly n).embed s.b)) (fun _ => by simp) ?_
  intro j _
  have he : priceHub (n:=n) (Key.perm s.s ((assembly n).embed s.b) j) = X ↔
      priceHub (n:=n) j = moveHub s X := by
    constructor
    · intro h
      exact (priceHub_move s j).symm.trans (congrArg (moveHub s) h)
    · intro h
      apply price_moveHub_injective s
      rw [priceHub_move,h]
  have hp : priceCorrection SU.group f c j.positive (flashA s V) =
      priceCorrection SU.group f c (Key.perm s.s ((assembly n).embed s.b) j).positive V := by
    rw [revoke,priceCorrection_polar,priceCorrection_oriented]
  simp only [he,hp]

theorem priceInk_paint (f : ℝ → ℝ) (c : ℝ) (X : Scree.Hub n) (V : Pane n)
    (b d : Bool) (U : UNI (Single n)) :
    paintR b d U (priceInk f c X V) = priceInk f c X V := by
  rw [priceInk_scalar,priceScalar_paint]

theorem priceInk_incX (f : ℝ → ℝ) (c : ℝ) (Q : Sweep n → Prop)
    (a : RG.BudgetPoint) (h δ : ℝ)
    (hw : ∃ v : Scree.Hub n → ℝ,
      (∀ X, PressB a X (priceInk f c X) h (v X)) ∧ ∀ x : Skye.Seat n,
      (∑ X : Scree.Hub n, if x = X.val.1 then a.mass X.val.2 (v X) else 0) ≤ δ) :
    IncX Q (priceInk f c) a h δ := by
  refine ⟨hw,fun s _ U _ X V => ?_⟩
  rw [priceInk_sym,priceInk_paint]

end Paper.Occupied
end
end

section
section
/-! ### Scalar forced activities in the physical fermion algebra

Freezing the increments near the inventory leaves only the zero-order
jet of the scalar coefficient. Only the empty fermion address contributes
to the tariff, including for arbitrary real h. -/

set_option autoImplicit false
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
noncomputable section
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.RG MeasureTheory
open YM.CF.Cube YM.CF.Fock YM.CF.Skye YM.CF.Scree YM.CF.Tulip YM.CF.Pastry
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace ContDiff Classical
attribute [local instance] opCStarAlgebra

variable {n : Side}

private theorem priceForce_constant {a : BudgetPoint} {o : Skye.Seat n} {c : ℂ} {C : ℝ}
    (hc : ‖c‖ ≤ C) : Signs a o (fun _ : Scree.tangD n => c) C := by
  have hC := (norm_nonneg c).trans hc
  refine ⟨hC,contDiff_const.contDiffAt,fun j _ k _ => ?_⟩
  cases j with
  | zero => exact hc
  | succ j => simpa [iteratedFDeriv_succ_const] using hC

theorem priceScalar_force (a : BudgetPoint) (X : Scree.Force n) (F : Pane n → ℝ)
    (h : ℝ) {C : ℝ}
    (hl : LocalOn X.val.1.val.2 F) (hg : GaugeInvariant F) (hm : Measurable F)
    (hi : RG.inspected X.val.2 ⊆ X.val.1.val.2)
    (hp : ∀ V, F V ≠ 0 → X.val.2 ⊆ RG.flags a.threshold V)
    (hf : ∀ V : Pane n, ∀ z : Scree.tangD n,
      F (RG.increment V (Scree.openG a X.val.2 z)) = F V)
    (hb : ∀ V, |F V| ≤ C) :
    ForceB a X (fun U => priceScalar n (F U.1)) h C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 1)
  refine ⟨fun V W _ _ he _ => congrArg (priceScalar n) (hl V W he),?_,
    fun hne => (hne hi).elim,
    (priceScalar n).continuous.measurable.comp (hm.comp measurable_fst),
    ?_,?_,?_,Pi.single ∅ C,?_,?_,?_⟩
  · intro U
    change Flour (camp X.val.1.val.2) (F U.1 • (1 : FC (Dwell n)))
    exact Flour.grainE.rsmul _
  · intro U hu
    apply hp U.1
    intro hz
    apply hu
    change priceScalar n (F U.1) = 0
    rw [hz,map_zero]
  · intro V τ g
    change priceScalar n (F (YM.Lattice.gauge g V)) =
      paintR false false (tradew n g) (priceScalar n (F V))
    rw [hg g V]
    change F V • (1 : Cipher n) = paintR false false (tradew n g) (F V • 1)
    rw [map_smul,map_one]
  · intro U
    change Neutral (F U.1 • (1 : Cipher n))
    exact Neutral.one.rsmul _
  · intro z
    rw [Pi.single_apply]
    split
    · exact hC
    · exact le_rfl
  · intro U _ z
    by_cases hz : z = ∅
    · subst z
      simp only [hf,Pi.single_eq_same,priceScalar_crumb,if_true]
      apply priceForce_constant
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact hb U.1
    · simp only [Pi.single_eq_of_ne hz,priceScalar_crumb,if_neg hz]
      exact Vale.sign_nil a X.val.1.val.1
  · apply le_of_eq
    simp [Pi.single_apply,Scree.tariff,endL,mul_ite]

end Paper.Occupied
end
end

section
/-! ### Scalar forced addresses with one share at each anchor in the inventory -/
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 24000
namespace Paper.Occupied
open YM YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.WilsonStartup.Start
open YM.CF YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Classical Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section

variable {n : Side} {D : Clip} {a : BudgetPoint} {r : ℝ → ℝ}
variable {l σ κ γ b M : ℝ}

def priceEligible (a : BudgetPoint) (X : Scree.Force n) : Prop :=
  Ac.Spark (pad a) X.val.2 ∧ X.val.1.val.2 = region a X.val.2 ∧ X.val.1.val.1 ∈ X.val.2

def priceRail (r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ) (X : Scree.Force n)
    (V : Pane n) : ℝ :=
  if priceEligible a X then (X.val.2.card : ℝ)⁻¹ * priceLive r D a b X.val.2 V else 0

def priceFuel (r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ) : ForceBudget n :=
  fun X U => priceScalar n (priceRail r D a b X U.1)

def priceFare (a : BudgetPoint) (σ : ℝ) (X : Scree.Force n) : ℝ :=
  if priceEligible a X then (X.val.2.card : ℝ)⁻¹ * Real.exp (-σ * (X.val.2.card : ℝ)) else 0

theorem priceRail_frozen (r : ℝ → ℝ) (hD : Decent D a) (ha : 6 ≤ a.B)
    (b : ℝ) (X : Scree.Force n) (V : Pane n) (z : Scree.tangD n) :
    priceRail r D a b X (RG.increment V (openG a X.val.2 z)) = priceRail r D a b X V := by
  have he := price_openG_agrees hD.radius X.val.2 V z
  have hv : Agrees (region a X.val.2) (RG.increment V (openG a X.val.2 z)) V :=
    agrees_mono he (fun _ hx => Finset.mem_union_left _ hx)
  simp only [priceRail,priceLive_local r hD ha b X.val.2 _ V hv]

theorem priceRail_press (hr : Continuous r) (hD : Decent D a) (ha : 6 ≤ a.B)
    (hM : 0 ≤ M) (hv : ∀ g : SU.group.El, |r (SU.group.chord g ^ 2)| ≤ Real.exp M)
    (h : Loan a l σ κ γ) (hc : 24*M ≤ κ) (hb : l ≤ b)
    (X : Scree.Force n) (q : ℝ) :
    ForceB a X (priceFuel r D a b X) q (priceFare a σ X) := by
  by_cases hX : priceEligible a X
  · have hs := hX.2.1
    refine priceScalar_force a X (priceRail r D a b X) q ?_ ?_ ?_ ?_ ?_
      (priceRail_frozen r hD ha b X) ?_
    · intro V W he
      rw [hs] at he
      simp only [priceRail,priceLive_local r hD ha b X.val.2 V W he]
    · intro g V
      simp only [priceRail,priceLive_gauge r D a b X.val.2 g V]
    · unfold priceRail
      simp only [if_pos hX]
      exact measurable_const.mul (priceLive_meas hr D a b X.val.2)
    · rw [hs]
      exact price_inspected_subset hD.radius _
    · intro V hV
      rw [priceRail,if_pos hX] at hV
      exact priceLive_protect r D a b _ V (right_ne_zero_of_mul hV)
    intro V
    rw [priceRail,priceFare,if_pos hX,if_pos hX,abs_mul,abs_of_nonneg (by positivity :
      0 ≤ (X.val.2.card:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (priceLive_bound hD hM hv h hc hb _ _) (by positivity)
  have hzero : priceFuel r D a b X = 0 := by
    funext U
    simp [priceFuel,priceRail,hX]
  rw [hzero,priceFare,if_neg hX]
  exact Vale.rinsed ..

end
end Paper.Occupied
end

section
/-! ### Counting anchor shares in the forced packet budget -/

set_option maxHeartbeats 850000
namespace Paper.Occupied
open YM YM.RG YM.Lattice YM.WilsonStartup YM.WilsonStartup.Start
open YM.CF YM.CF.Cube
open scoped Classical

variable {n : Side} {a : BudgetPoint} {σ γ : ℝ}

/-- For fixed inventory the region is determined. Thus the anchor alone
distinguishes eligible addresses in this fiber. -/
theorem priceFare_card (a : BudgetPoint) (Y : Support (More n)) :
    ((Finset.univ.filter (priceEligible a (n := n))).filter
      (fun X => X.val.2 = Y)).card ≤ Y.card := by
  refine Finset.card_le_card_of_injOn (fun X : Scree.Force n => X.val.1.val.1) ?_ ?_
  · intro X hX
    obtain ⟨hx, he⟩ := Finset.mem_filter.mp hX
    have hp : priceEligible a X := (Finset.mem_filter.mp hx).2
    rw [← he]
    exact hp.2.2
  · intro X hX Z hZ he
    obtain ⟨hx, hxY⟩ := Finset.mem_filter.mp hX
    obtain ⟨hz, hzY⟩ := Finset.mem_filter.mp hZ
    have hp : priceEligible a X := (Finset.mem_filter.mp hx).2
    have hq : priceEligible a Z := (Finset.mem_filter.mp hz).2
    have hv : X.val.2 = Z.val.2 := hxY.trans hzY.symm
    have hs : X.val.1.val.2 = Z.val.1.val.2 :=
      hp.2.1.trans ((congrArg (region a) hv).trans hq.2.1.symm)
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext he hs)) hv)

private theorem priceFare_shares (a : BudgetPoint) (H : Support (More n) → ℝ)
    (hH : ∀ Y, 0 ≤ H Y) :
    (∑ X ∈ Finset.univ.filter (priceEligible a (n := n)),
      (X.val.2.card : ℝ)⁻¹ * H X.val.2) ≤ ∑ Y, H Y := by
  let S := Finset.univ.filter (priceEligible a (n := n))
  let g := fun X : Scree.Force n => X.val.2
  refine le_trans (Finset.sum_fiberwise' S g (fun Y => (Y.card : ℝ)⁻¹ * H Y)).symm.le ?_
  refine Finset.sum_le_sum fun Y _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  apply mul_le_of_le_one_left (hH Y)
  have hcard : ((S.filter (fun X => g X = Y)).card : ℝ) ≤ (Y.card : ℝ) :=
    Nat.cast_le.mpr (priceFare_card a Y)
  exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (Y.card : ℝ)⁻¹)).trans
    mul_inv_le_one

theorem priceFare_sum (h : PacketCost a σ (a.supportExponent + 1) γ) (x : Skye.Seat n) :
    (∑ X : Scree.Force n, if x ∈ X.val.1.val.2 then
      a.mass X.val.1.val.2 (priceFare a σ X) else 0) ≤ Real.exp γ - 1 := by
  have hcost : PacketCost a σ a.supportExponent γ := by
    refine ⟨a.exponent_pos.le, h.room, le_trans ?_ h.bids⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    linarith
  let H := Ac.roots (pad a (n := More n)) a.B (fun _ => Real.exp (-σ)) a.supportExponent x
  have hH : SumBudget H (Real.exp γ - 1) :=
    Ac.forest (pad a) a.B hcost.exponent (fun _ => (Real.exp_pos _).le)
      hcost.coins hcost.room hcost.gamma x
  let S := Finset.univ.filter (priceEligible a (n := n))
  let F (X : Scree.Force n) := if x ∈ X.val.1.val.2 then
    a.mass X.val.1.val.2 (priceFare a σ X) else 0
  calc
    (∑ X, F X) = ∑ X ∈ S, F X := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun X hX hx => ?_
      have he : ¬ priceEligible a X := fun e => hx (Finset.mem_filter.mpr ⟨hX, e⟩)
      simp [F, priceFare, he, BudgetPoint.mass]
    _ = ∑ X ∈ S, (X.val.2.card : ℝ)⁻¹ * H X.val.2 := by
      refine Finset.sum_congr rfl fun X hX => ?_
      have he : priceEligible a X := (Finset.mem_filter.mp hX).2
      unfold F priceFare H Ac.roots BudgetPoint.mass
      rw [if_pos he, he.2.1]
      simp only [region, he.1, true_and, Finset.prod_const, ← Real.exp_nat_mul]
      rw [mul_comm (-σ)]
      split_ifs <;> ring
    _ ≤ ∑ Y, H Y := priceFare_shares a H hH.1
    _ ≤ Real.exp γ - 1 :=
      (hH.2.1.sum_le_tsum Finset.univ (fun Y _ => hH.1 Y)).trans hH.2.2

end Paper.Occupied
end

section
/-! ### Identifying the inventories of a disjoint covering family -/

set_option maxHeartbeats 650000
namespace Paper.Occupied
open YM YM.RG YM.Lattice YM.WilsonStartup
open YM.CF YM.CF.Cube YM.CF.Scree YM.CF.Skye
open scoped Classical

theorem price_inventory_iff {n : Side} {a : BudgetPoint} (S : Finset (Scree.Force n))
    (V : Pane n) (hs : ∀ X ∈ S, priceEligible a X) :
    coverF a S V ∧ (S : Set (Scree.Force n)).PairwiseDisjoint (fun X => X.val.1.val.2) ↔
      S.image (fun X => X.val.2) = parts a (flags a.threshold V) ∧
        Set.InjOn (fun X => X.val.2) (S : Set (Scree.Force n)) := by
  let Y : Scree.Force n → Support (More n) := fun X => X.val.2
  have hu : (S.image Y).biUnion id = S.biUnion Y := Finset.image_biUnion
  constructor
  · rintro ⟨hcover, hdis⟩
    constructor
    · have hc : ∀ q ∈ S.image Y, Ac.Spark (pad a) q := by
        intro q hq
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hq
        exact (hs X hX).1
      have hp : (S.image Y : Set (Support (More n))).PairwiseDisjoint (region a) := by
        intro p hp q hq hne
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.mp hq
        change Disjoint (region a X.val.2) (region a Z.val.2)
        rw [← (hs X hX).2.1, ← (hs Z hZ).2.1]
        exact hdis hX hZ (fun he => hne (congrArg Y he))
      have he := Ac.separates (pad a) (S.image Y) hc hp
      have hv : (S.image Y).biUnion id = flags a.threshold V := hu.trans hcover
      rw [hv] at he
      exact he.symm
    · intro X hX Z hZ he
      by_contra hne
      obtain ⟨y, hy⟩ := X.property.1
      change X.val.2 = Z.val.2 at he
      have hz : y ∈ Z.val.2 := by rw [← he]; exact hy
      exact Finset.disjoint_left.mp (hdis hX hZ hne) (X.property.2 hy) (Z.property.2 hz)
  · rintro ⟨himage, hinj⟩
    change S.image Y = parts a (flags a.threshold V) at himage
    constructor
    · change S.biUnion Y = flags a.threshold V
      rw [← hu, himage]
      exact Ac.reconstruct (pad a) (flags a.threshold V)
    · have hmem (X : Scree.Force n) (hX : X ∈ S) :
          X.val.2 ∈ parts a (flags a.threshold V) := by
        rw [← himage]
        exact Finset.mem_image_of_mem Y hX
      intro X hX Z hZ hne
      change Disjoint X.val.1.val.2 Z.val.1.val.2
      rw [(hs X hX).2.1, (hs Z hZ).2.1]
      exact Ac.separate (pad a) (flags a.threshold V) (hmem X hX) (hmem Z hZ)
        (fun he => hne (hinj hX hZ he))

end Paper.Occupied
end
end

section
section
/-! ### Mixed-direction and fermion tariff at all actual regular addresses -/
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 24000
namespace Paper.Occupied
open YM YM.Lattice YM.Wilson YM.WilsonStartup YM.WilsonStartup.Start YM.RG
open YM.CF YM.CF.Cube YM.CF.Spire YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator Classical ContDiff
attribute [local instance] opCStarAlgebra
noncomputable section

theorem priceInk_cost (k : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (n : Side) (a : BudgetPoint) (f : ℝ → ℝ) (c C h : ℝ),
      a.order = k → ContDiff ℝ ∞ f → 0 ≤ C →
      (∀ (p : WilsonStartup.Cell (More n)) (o : Seat n), o ∈ touched p →
        a.supBounds o (touched p) (priceCorrection SU.group f c p) C) →
      ∀ Q : Sweep n → Prop, IncX Q (priceInk f c) a h
        (Fintype.card PlaqAxes * (overhead a * (S*C))) := by
  obtain ⟨S,hS,hjet⟩ := priceScalar_press k
  refine ⟨S,hS,?_⟩
  intro n a f c C h ha hf hC hb Q
  apply priceInk_incX
  let F : Key (More n) → InkD n := fun i V =>
    priceScalar n (share * priceCorrection SU.group f c i.positive V)
  let t := S * (‖share‖ * C)
  refine priceBundle (priceHub (n:=n)) F (fun _ => t) (fun i => ?_) (fun x => ?_)
  · refine hjet n a (priceHub i) (share • priceCorrection SU.group f c i.positive)
      (‖share‖*C) h ha ?_ ?_
    · change a.Regular i.skin _
      rw [Key.skin_positive]
      exact times_reg share (priceCorrection_regular SU.group hf _ _ _)
    have he : i.native ∈ touched i.positive := i.skin_positive ▸ i.native_mem
    change a.supBounds i.native i.skin _ _
    rw [Key.skin_positive]
    exact times_bound share (hb i.positive i.native he)
  have ht := priceSheet_sum a x (mul_nonneg hS hC)
  rw [Fintype.sum_sum_type] at ht
  simp only [Sum.elim_inl,Sum.elim_inr,BudgetPoint.mass,mul_zero,ite_self,
    Finset.sum_const_zero,add_zero,norm_neg] at ht
  refine le_trans (le_of_eq ?_) ht
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if x = i.native then a.mass i.skin t else 0) =
    if i.native = x then Real.exp _ * (‖share‖ * (S*C)) else 0
  by_cases hx : x = i.native
  · rw [if_pos hx,if_pos hx.symm,BudgetPoint.mass,show t = ‖share‖ * (S*C) from mul_left_comm ..]
    rfl
  rw [if_neg hx,if_neg (Ne.symm hx)]

end
end Paper.Occupied
end

section
/-! ### Uniform smallness of the regular scalar activity on the Month schedule -/

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 24000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.CF.Cube YM.CF.Vale YM.CF.Thera
open YM.CF.Paige YM.CF.Vale.Grace YM.CF.Skye YM.CF.Scree YM.CF.Spire YM.CF.Peaks
open Filter ConnectedCutoff YM.WilsonStartup YM.WilsonStartup.Start
open scoped ContDiff Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra

variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ : ℝ} {B : Side} {U : Grasp V.U B δ}

theorem price_inc_small (W : GivenX V U) {w : SU2 → ℝ} (hw : IsCutoff w)
    {x : ℝ} (hx : 0 < x) (hD : K.top.clip.direct ≤ 1) :
    ∃ (d : ℝ) (f : ℝ → ℝ), matchedShift w d ∧ ContDiff ℝ ∞ f ∧ f 0 = 0 ∧
      _root_.deriv f 0 = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop,
      ∀ (n : ℕ) (T : Month x 1 6 2 n V W) (b : ℝ), matchedX (hat R.L x (i+1)) b →
      (∀ g : SU2, size g ≤ (T.a (i+1)).threshold → 0 < w g ∧ f (size g ^ 2) =
        Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2) ∧
      ∀ (m : Side) (h : ℝ) (Q : Sweep m → Prop),
        IncX Q (priceInk f (b*(1-K.top.clip.direct))) (T.a (i+1)) h
          (ε * meshSmallness R.L x i) := by
  obtain ⟨d, f, hd, hf, hf0, hf1, hmonth⟩ := price_month W hw hx hD
  obtain ⟨S, hS, hcost⟩ := priceInk_cost 6
  let A := (Fintype.card PlaqAxes : ℝ) * Real.exp (1*5^4) * S
  have hA : 0 ≤ A := by unfold A; positivity
  have hp : 0 < A + 1 := by positivity
  refine ⟨d, f, hd, hf, hf0, hf1, fun ε he => ?_⟩
  filter_upwards [hmonth (ε / (A+1)) (div_pos he hp)] with i hi
  intro n T b hb
  obtain ⟨hg, hbounds⟩ := hi n T b hb
  refine ⟨hg, fun m h Q => ?_⟩
  have hu : 0 ≤ meshSmallness R.L x i :=
    (one_div_nonneg.mpr (hx.le.trans (crown R.L x (i+1)))).trans (meshSmallness_lower R.L hx i)
  let C := ε / (A+1) * meshSmallness R.L x i
  have hC : 0 ≤ C := mul_nonneg (div_pos he hp).le hu
  have hreg := hcost m (T.a (i+1)) f (b*(1-K.top.clip.direct)) C h
    (T.boot (i+1)).2.2.2.2 hf hC (fun p o ho => hbounds (m := More m) p o ho) Q
  obtain ⟨v, hv, hvsum⟩ := hreg.weight
  refine ⟨⟨v, hv, fun y => (hvsum y).trans ?_⟩, hreg.face⟩
  rw [overhead, (T.boot (i+1)).2.2.1, ← mul_assoc, ← mul_assoc]
  calc
    A * C ≤ (A + 1) * C := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hC
    _ = ε * meshSmallness R.L x i := by
      unfold C
      rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']

end Paper.Occupied
end

section
/-! Sweep covariance of the forced scalar contribution, including its admission test. -/
set_option autoImplicit false
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
noncomputable section
namespace Paper.Occupied
open YM YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.WilsonStartup.Start
open YM.CF YM.CF.Cube YM.CF.Spire YM.CF.Skye YM.CF.Scree YM.CF.Tulip ConnectedCutoff
open scoped Classical Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra

variable {n : Side}

/-- Both masks in the small-plaquette branch survive charge conjugation.
For SU(2), the squared curvature is determined by the price. -/
theorem price_due_echo (D : Clip) (a : BudgetPoint) (V : Config SU.group n)
    (p : WilsonStartup.Cell n) :
    due (G:=SU.group) D a (Reef.echo V) p = due D a V p := by
  have hf : flags (G:=SU.group) a.threshold (Reef.echo V) = flags a.threshold V :=
    flagsQ true V a.threshold
  have hk : PathData.kept (G:=SU.group) D a.threshold p.1 (Reef.echo V) ↔
      PathData.kept D a.threshold p.1 V := by
    simp only [PathData.kept,faceValue,Reef.echo_t,Reef.cool]
  simp only [due,Healthy,hf,hk,curvature_sq,faceValue,Reef.echo_t,Reef.cold,Reef.cool]

theorem price_charge_polar (D : Clip) (a : BudgetPoint) (X : Support n)
    (q : Bool) (V : Config SU.group n) :
    charge (G:=SU.group) D a X (polarT q ∘ V) = charge D a X V := by
  cases q with
  | false => rfl
  | true =>
    change charge (G:=SU.group) D a X (Reef.echo V) = _
    simp only [charge,Key.owed,Key.frame,Reef.echo_p,price_due_echo]

theorem priceAttach_polar (r : ℝ → ℝ) (X : Support n) (q : Bool)
    (V : Config SU.group n) :
    priceAttach (G:=SU.group) r X (polarT q ∘ V) = priceAttach r X V := by
  cases q with
  | false => rfl
  | true =>
    change priceAttach (G:=SU.group) r X (Reef.echo V) = _
    simp only [priceAttach,faceValue,Reef.echo_t,Reef.cool]

theorem price_sweep_inverse (s : Sweep n) (X : Support (More n)) :
    (X.map (boxA s).symm.toEmbedding).image (affine s.s ((assembly n).embed s.b)) = X := by
  have he : affine s.s ((assembly n).embed s.b) ∘ (boxA s).symm.toEmbedding = id := by
    funext x
    change affine s.s ((assembly n).embed s.b) ((boxA s).symm x) = x
    rw [← sitA s,Equiv.apply_symm_apply]
  rw [Finset.map_eq_image,Finset.image_image,he,Finset.image_id]

theorem priceEligible_move (a : BudgetPoint) (s : Sweep n) (X : Scree.Force n) :
    priceEligible a (moveForce s X) ↔ priceEligible a X := by
  have hs := spark_transport a (X.val.2.map (boxA s).symm.toEmbedding)
    s.s ((assembly n).embed s.b)
  rw [price_sweep_inverse] at hs
  have hr : X.val.1.val.2.map (boxA s).symm.toEmbedding =
      region a (X.val.2.map (boxA s).symm.toEmbedding) ↔
      X.val.1.val.2 = region a X.val.2 := by
    rw [← Finset.image_inj (aff_inj s.s ((assembly n).embed s.b)),← region_image,
      price_sweep_inverse,price_sweep_inverse]
  have hm : (boxA s).symm X.val.1.val.1 ∈ X.val.2.map (boxA s).symm.toEmbedding ↔
      X.val.1.val.1 ∈ X.val.2 := Finset.mem_map' (boxA s).symm.toEmbedding
  exact and_congr hs.symm (and_congr hr hm)

theorem priceLive_sym (r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ)
    (s : Sweep n) (X : Support (More n)) (V : Pane n) :
    priceLive r D a b (X.map (boxA s).symm.toEmbedding) (flashA s V) =
      priceLive r D a b X V := by
  have hf : X.map (boxA s).symm.toEmbedding ⊆ flags a.threshold (flashA s V) ↔
      X ⊆ flags a.threshold V := by
    rw [flagsA,Finset.map_subset_map]
  have hc : charge D a (X.map (boxA s).symm.toEmbedding) (flashA s V) =
      charge D a X V := by
    rw [revoke,price_charge_polar,← charge_oriented,price_sweep_inverse]
  have ht : priceAttach r (X.map (boxA s).symm.toEmbedding) (flashA s V) =
      priceAttach r X V := by
    rw [revoke,priceAttach_polar,← priceAttach_oriented,price_sweep_inverse]
  simp only [priceLive,hf,hc,ht]

theorem priceRail_sym (r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ)
    (s : Sweep n) (X : Scree.Force n) (V : Pane n) :
    priceRail r D a b (moveForce s X) (flashA s V) = priceRail r D a b X V := by
  have hm : (moveForce s X).val.2 = X.val.2.map (boxA s).symm.toEmbedding := rfl
  simp only [priceRail,priceEligible_move,hm,Finset.card_map,priceLive_sym]

theorem priceFuel_sym (r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ)
    (s : Sweep n) (X : Scree.Force n) (V : Pane n) (τ : Ids n) :
    priceFuel r D a b (moveForce s X) (flashA s V,bun s τ) = priceFuel r D a b X (V,τ) :=
  congrArg (priceScalar n) (priceRail_sym r D a b s X V)

theorem priceFuel_dark (r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ)
    (Q : Sweep n → Prop) (h δ : ℝ)
    (hw : ∃ v : Scree.Force n → ℝ,
      (∀ X, ForceB a X (priceFuel r D a b X) h (v X)) ∧ ∀ x : Skye.Seat n,
      (∑ X : Scree.Force n,
        if x ∈ X.val.1.val.2 then a.mass X.val.1.val.2 (v X) else 0) ≤ δ) :
    Dark Q (priceFuel r D a b) a h δ := by
  refine ⟨hw,fun s _ U _ X V τ _ => ?_⟩
  rw [priceFuel_sym]
  unfold priceFuel
  rw [priceScalar_paint]

end Paper.Occupied
end
end

section
/-! Exact sum over the admissible labels of one connected inventory. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 24000

namespace Paper.Occupied
open YM YM.RG YM.Lattice YM.Wilson YM.WilsonStartup
open YM.CF YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Classical Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section

variable {n : Side}

abbrev PriceChart (a : BudgetPoint) (Y : Support (More n)) :=
  {X : Scree.Force n // priceEligible a X ∧ X.val.2 = Y}

/-- Every site of the inventory supplies one anchor. -/
def priceAnchor (a : BudgetPoint) (Y : Support (More n)) (x : ↥Y) : Scree.Force n :=
  ⟨(⟨(x.val,region a Y),subset_region a Y x.property⟩,Y),
    ⟨x.val,x.property⟩,subset_region a Y⟩

def priceAnchorEquiv (a : BudgetPoint) (Y : Support (More n)) (hY : Ac.Spark (pad a) Y) :
    ↥Y ≃ PriceChart (n:=n) a Y where
  toFun x := ⟨priceAnchor (n:=n) a Y x,⟨hY,rfl,x.property⟩,rfl⟩
  invFun X := ⟨X.val.val.1.val.1,
    Eq.mp (congrArg (fun Z : Support (More n) => X.val.val.1.val.1 ∈ Z) X.property.2)
      X.property.1.2.2⟩
  left_inv _ := rfl
  right_inv X := by
    have hs : region a Y = X.val.val.1.val.2 :=
      (congrArg (region a) X.property.2.symm).trans X.property.1.2.1.symm
    exact Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl hs)) X.property.2.symm))

theorem priceChart_card (a : BudgetPoint) (Y : Support (More n)) (hY : Ac.Spark (pad a) Y) :
    Fintype.card (PriceChart (n:=n) a Y) = Y.card :=
  (Fintype.card_congr (priceAnchorEquiv (n:=n) a Y hY).symm).trans (Fintype.card_coe Y)

/-- Coverage leaves no flags in the part of the region checked by the strict clamp. -/
theorem priceAnchor_open (a : BudgetPoint) (W : Skye.Orbit n)
    (hW : Rue.FleetS a.threshold W.1) (Y : Support (More n))
    (hY : Y ∈ parts a (flags a.threshold W.1)) (X : PriceChart (n:=n) a Y) :
    boundF X.val a W.1 := by
  unfold boundF
  rw [X.property.1.2.1,X.property.2]
  apply (Rue.shoreK a.threshold W.1 hW _).mp
  refine Finset.disjoint_left.mpr fun x hx hf => ?_
  obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hx
  have hi := Finset.mem_inter.mpr ⟨hr,hf⟩
  rw [coverage a _ hY] at hi
  exact hn hi

theorem priceAnchor_value (r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ)
    (W : Skye.Orbit n) (hW : Rue.FleetS a.threshold W.1) (Y : Support (More n))
    (hY : Y ∈ parts a (flags a.threshold W.1)) (X : PriceChart (n:=n) a Y) :
    Scree.clamp a X.val (priceFuel r D a b X.val) W =
      priceScalar n ((Y.card : ℝ)⁻¹ *
        (Real.exp (-b * charge D a Y W.1) * priceAttach r Y W.1)) := by
  rw [Scree.clamp,if_pos (priceAnchor_open a W hW Y hY X)]
  change priceScalar n (priceRail r D a b X.val W.1) = _
  have hs := (Ac.lives (pad a) (flags a.threshold W.1) hY).1
  rw [priceRail,if_pos X.property.1,X.property.2,priceLive,if_pos hs]

theorem priceAnchor_sum (r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ)
    (W : Skye.Orbit n) (hW : Rue.FleetS a.threshold W.1) (Y : Support (More n))
    (hY : Y ∈ parts a (flags a.threshold W.1)) :
    (∑ X : PriceChart (n:=n) a Y, Scree.clamp a X.val (priceFuel r D a b X.val) W) =
      priceScalar n (Real.exp (-b * charge D a Y W.1) * priceAttach r Y W.1) := by
  have hs := (Ac.lives (pad a) (flags a.threshold W.1) hY).2
  have hpos : (0 : ℝ) < Y.card := by exact_mod_cast Finset.card_pos.mpr hs.1
  simp_rw [priceAnchor_value r D a b W hW Y hY]
  rw [Finset.sum_const,Finset.card_univ,priceChart_card (n:=n) a Y hs,
    ← Nat.cast_smul_eq_nsmul ℝ,← map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul]

theorem priceAnchor_sum_filter (r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ)
    (W : Skye.Orbit n) (hW : Rue.FleetS a.threshold W.1) (Y : Support (More n))
    (hY : Y ∈ parts a (flags a.threshold W.1)) :
    (∑ X : Scree.Force n with priceEligible a X ∧ X.val.2 = Y,
      Scree.clamp a X (priceFuel r D a b X) W) =
      priceScalar n (Real.exp (-b * charge D a Y W.1) * priceAttach r Y W.1) := by
  rw [Finset.sum_subtype (p:=fun X : Scree.Force n => priceEligible a X ∧ X.val.2 = Y)
    (Finset.univ.filter (fun X : Scree.Force n => priceEligible a X ∧ X.val.2 = Y))
    (by intro X; simp) (fun X => Scree.clamp a X (priceFuel r D a b X) W)]
  exact priceAnchor_sum r D a b W hW Y hY

end
end Paper.Occupied
end

section
/-! ### Exact readout of the anchored compulsory gas in the fermion algebra -/
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.RG YM.Lattice YM.Wilson YM.WilsonStartup
open YM.CF YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Classical Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section

variable {n : Side} {a : BudgetPoint} {D : Clip}

theorem priceScalar_algebra (n : Side) (x : ℝ) :
    priceScalar n x = algebraMap ℝ (Cipher n) x := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

theorem priceScalar_exp (n : Side) (x : ℝ) :
    NormedSpace.exp (priceScalar n x) = priceScalar n (Real.exp x) := by
  letI : NormedAlgebra ℚ (Cipher n) := NormedAlgebra.restrictScalars ℚ ℝ (Cipher n)
  have hc : Continuous (algebraMap ℝ (Cipher n)) := by
    rw [show (algebraMap ℝ (Cipher n) : ℝ → Cipher n) = priceScalar n from
      funext fun y => (priceScalar_algebra n y).symm]
    exact (priceScalar n).continuous
  rw [priceScalar_algebra,priceScalar_algebra,← NormedSpace.map_exp _ hc,Real.exp_eq_exp_ℝ]

theorem price_clamp_zero (r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ)
    (W : Skye.Orbit n) (X : Scree.Force n) (hx : ¬ priceEligible a X) :
    Scree.clamp a X (priceFuel r D a b X) W = 0 := by
  simp [Scree.clamp,priceFuel,priceRail,hx]

set_option maxHeartbeats 700000 in
theorem price_fuel_parts (r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ)
    (W : Skye.Orbit n) :
    fueled a (priceFuel r D a b) W =
      ∏ Y ∈ parts a (flags a.threshold W.1),
      ∑ X : PriceChart (n:=n) a Y, Scree.clamp a X.val (priceFuel r D a b X.val) W := by
  unfold fueled
  have hp := priceChoices (R:=Cipher n) (fun X : Scree.Force n => X.val.2) (priceEligible a)
    (parts a (flags a.threshold W.1)) (fun X => Scree.clamp a X (priceFuel r D a b X) W)
  refine Eq.trans ?_ hp.symm
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hs : ∀ X ∈ S, priceEligible a X
  · have hi := price_inventory_iff S W.1 hs
    by_cases hh : coverF a S W.1 ∧
        (S : Set (Scree.Force n)).PairwiseDisjoint (fun X => X.val.1.val.2)
    · rw [if_pos hh,if_pos ⟨hs,hi.mp hh⟩]
    rw [if_neg hh,if_neg (fun h => hh (hi.mpr h.2))]
  obtain ⟨X,hX⟩ := not_forall.mp hs
  obtain ⟨hX,hne⟩ := Classical.not_imp.mp hX
  have hz : (∏ j ∈ S, Scree.clamp a j (priceFuel r D a b j) W) = 0 :=
    Finset.prod_eq_zero hX (price_clamp_zero r D a b W X hne)
  simp only [hz,ite_self]

theorem price_fueled (f r : ℝ → ℝ) (hD : Decent D a) (b : ℝ)
    (W : Skye.Orbit n) (hW : Rue.FleetS a.threshold W.1) :
    fueled a (priceFuel r D a b) W = priceScalar n
      ((pricePackets SU.group (More n) f r D a b).gas a W.1) := by
  rw [price_fuel_parts,pricePackets_gas f r hD]
  refine (Finset.prod_congr rfl (fun Y hY => priceAnchor_sum r D a b W hW Y hY)).trans ?_
  simp only [priceScalar_algebra]
  rw [← map_prod,Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum,
    charge_sum D a hD,priceAttach_parts r hD.radius]

theorem price_board (f r : ℝ → ℝ) (hD : Decent D a) (b : ℝ)
    (W : Skye.Orbit n) (hW : Rue.FleetS a.threshold W.1) :
    priceScalar n (Real.exp (-(Design.top SU.group D).inChannels D a b W.1)) *
      (NormedSpace.exp (exponentL a (priceInk f (b*(1-D.direct))) W.1) *
        fueled a (priceFuel r D a b) W) =
    priceScalar n ((priceRep D a b (pricePackets SU.group (More n) f r D a b)).eval W.1) := by
  rw [exponentL_priceInk _ _ _ _ hW,price_fueled f r hD b W hW,priceScalar_exp]
  simp only [priceScalar_algebra,← map_mul]
  rw [← mul_assoc,← Real.exp_add]
  unfold Rep.eval Rep.exponent priceRep
  dsimp only
  rw [zero_mul,zero_sub,sub_eq_add_neg]
  rfl

end
end Paper.Occupied
end

section
/-! The SU(2) top action is unchanged by averaging the cubic and quartic
coefficients with their charge conjugates, including at flagged plaquettes. -/
set_option autoImplicit false
set_option synthInstance.maxSize 24000
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace Paper.Occupied
open YM YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.CF ConnectedCutoff
open scoped Classical Matrix.Norms.Frobenius

variable {n : Side} {k : ℕ}

theorem price_pocket_unmasked (F : RG.Atom SU.group k) (V : Config SU.group n)
    (x : Site n) :
    (Reef.pocket k F).unmasked V x =
      (F.unmasked V x + F.unmasked (Reef.echo V) x) / 2 := by
  have ha (y : Fin k → SU.group.Color) :
      (Reef.pocket k F).poly y = (F.poly y + F.poly (Reef.frolic ∘ y)) / 2 :=
    Reef.aqua_e F y
  unfold RG.Atom.unmasked
  change (Reef.pocket k F).poly (fun i => (F.leg i).atSite V x) = _
  rw [ha]
  simp_rw [Reef.tollSlot]
  rfl

theorem price_pocket_placed (F : RG.Atom SU.group k) (a : BudgetPoint)
    (V : Config SU.group n) (x : Site n)
    (h : ∀ W : Config SU.group n, F.unmasked (Reef.echo W) x = F.unmasked W x) :
    (Reef.pocket k F).placed a V x = F.placed a V x := by
  have hs : (Reef.pocket k F).footprint x = F.footprint x := rfl
  have hf : (fun W : Config SU.group n => (Reef.pocket k F).unmasked W x) =
      (fun W => F.unmasked W x) := by
    funext W
    rw [price_pocket_unmasked,h W]
    ring
  unfold RG.Atom.placed
  rw [hs,hf]

private theorem price_solvent_panel (D : Clip) (u : SU.group.El) :
    Tensor.diagonal (Design.panel SU.group D) (SU.group.curvature u) =
      Design.bulk D * ((SU.group.price u * (2 - SU.group.price u)) ^ 2 / 8) := by
  have hp (x : SU.group.Color) :
      Tensor.diagonal (Design.panel SU.group D) x =
        Design.bulk D * Tensor.diagonal (fourth SU.group) x := by
    simp only [Tensor.diagonal,Design.panel,smul_apply,smul_eq_mul]
  rw [hp,su2_fourth,show (4 : ℕ) = 2 * 2 by decide,pow_mul,curvature_sq]

theorem price_solvent_cubic (D : Clip) (a : BudgetPoint) (V : Config SU.group n)
    (x : Site n) (i : ℕ) :
    ((Reef.solvent (Design.top SU.group D)).cubic i).placed a V x =
      ((Design.top SU.group D).cubic i).placed a V x := by
  change (Reef.pocket 3 ((Design.top SU.group D).cubic i)).placed a V x = _
  apply price_pocket_placed
  intro W
  simp only [Design.top,Design.extract_unmasked,Tensor.diagonal,zero_apply]

theorem price_solvent_quartic (D : Clip) (a : BudgetPoint) (V : Config SU.group n)
    (x : Site n) (i : ℕ) :
    ((Reef.solvent (Design.top SU.group D)).quartic i).placed a V x =
      ((Design.top SU.group D).quartic i).placed a V x := by
  change (Reef.pocket 4 ((Design.top SU.group D).quartic i)).placed a V x = _
  apply price_pocket_placed
  intro W
  dsimp only [Design.top,Design.four]
  split
  · simp only [Design.extract_unmasked,price_solvent_panel,faceValue,Reef.echo_t,Reef.cold]
  · simp only [Design.extract_unmasked,Tensor.diagonal,zero_apply]

theorem price_solvent_principal (D : Clip) (a : BudgetPoint) (b : ℝ)
    (V : Config SU.group n) :
    (Reef.solvent (Design.top SU.group D)).principal D a b V =
      (Design.top SU.group D).principal D a b V := by
  have h3 (x : Site n) :
      PathData.atomSeries (Reef.solvent (Design.top SU.group D)).cubic a V x =
        PathData.atomSeries (Design.top SU.group D).cubic a V x :=
    tsum_congr (price_solvent_cubic D a V x)
  have h4 (x : Site n) :
      PathData.atomSeries (Reef.solvent (Design.top SU.group D)).quartic a V x =
        PathData.atomSeries (Design.top SU.group D).quartic a V x :=
    tsum_congr (price_solvent_quartic D a V x)
  have hr : (Reef.solvent (Design.top SU.group D)).baseTerm D a V =
      (Design.top SU.group D).baseTerm D a V := rfl
  have hl : (Reef.solvent (Design.top SU.group D)).loop = (Design.top SU.group D).loop := rfl
  simp only [PathData.principal,h3,h4,hr,hl]

theorem price_solvent (D : Clip) (a : BudgetPoint) (b : ℝ) (V : Config SU.group n) :
    (Reef.solvent (Design.top SU.group D)).inChannels D a b V =
      (Design.top SU.group D).inChannels D a b V := by
  simp only [PathData.inChannels,price_solvent_principal]

end Paper.Occupied
end
end

section
/-! Readout of the regular and forced Wilson terms on the smoothed gluino vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000

namespace Paper.Occupied
open YM YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open YM.CF YM.CF.Cube YM.CF.Dial YM.CF.Tulip YM.CF.Paige YM.CF.Spire
open YM.CF.Skye YM.CF.Scree YM.CF.Vale
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
attribute [local instance] opCStarAlgebra
noncomputable section

variable {K : Pressure.Teller SU.group} {P : RG.Patch} {R : Precision.ChartRatio SU.group}
  {W : Hom.Postal} {n m B : Side} {e x : ℝ} {l : ℕ}
  {U : Pricing K.j P.L P.odd_side (Vault.Thread K.j)}

/-- The initial path and fermion data are those of the original launch. -/
def priceLaunch (A : Gold K P R W) (β : ℝ) (q : BudgetPoint) (f r : ℝ → ℝ)
    (n : Side) : GramM n :=
  { Vale.launch A β q n with
    F := priceInk f (β * (1 - K.top.clip.direct))
    K := priceFuel r K.top.clip q β }

/-- Multiplying by the real scalar before the Fock evaluation needs no division. -/
theorem priceTank (Z : Op (Single n)) (hZ : IsStarProjection Z) (Y : Cipher n)
    {u v : ℝ} (he : priceScalar n u * Y = priceScalar n v) (z : Phys n) :
    (u : ℂ) • acts (tank Z Y) z = (v : ℂ) • z := by
  have hc := congrArg (Pastry.nursery Z hZ).cook he
  simp only [map_mul,priceScalar_hollow,Pastry.cookH,smul_mul_assoc,one_mul] at hc
  rw [tank_eq Z Y hZ,← act_smul,hc,act_smul,act_one]

theorem priceLaunch_betaL (A : Gold K P R W) (β : ℝ) (q : BudgetPoint) (f r : ℝ → ℝ)
    (T : Scree.Loom n) (V : Skye.Orbit n) :
    (priceLaunch A β q f r n).betaL T V =
      ((-(Design.top SU.group K.top.clip).inChannels K.top.clip q β V.1 : ℝ) : ℂ) := by
  change (0 : ℂ) - (((A.path 0).inChannels K.top.clip q β V.1 : ℝ) : ℂ) -
    Pec.pigment (0 : Pec.Pride n) (T V) = _
  rw [Vale.pig_b,sub_zero,zero_sub,A.born,price_solvent,Complex.ofReal_neg]

theorem priceLaunch_board (A : Gold K P R W) (β : ℝ) (q : BudgetPoint) (f r : ℝ → ℝ)
    (hD : Decent K.top.clip q) (V : Skye.Orbit n) (hV : Rue.FleetS q.threshold V.1) :
    priceScalar n (Real.exp (-(Design.top SU.group K.top.clip).inChannels K.top.clip q β V.1)) *
      (priceLaunch A β q f r n).board V =
    priceScalar n ((priceRep K.top.clip q β
      (pricePackets SU.group (More n) f r K.top.clip q β)).eval V.1) := by
  change priceScalar n (Real.exp (-(Design.top SU.group K.top.clip).inChannels K.top.clip q β V.1)) *
    (NormedSpace.exp (exponentL q (priceInk f (β * (1-K.top.clip.direct))) V.1 +
      exponentL q 0 V.1) * fueled q (priceFuel r K.top.clip q β) V) = _
  rw [Vale.still_Footprint,add_zero]
  exact price_board f r hD β V hV

local notation "N" => (CSide m B)

/-- Nonempty flags keep their full packet factor. The gluino still reads T V. -/
theorem price_denZ (A : Gold K P R W) (β : ℝ) (q : BudgetPoint) (f r : ℝ → ℝ)
    (D : Grasp U B e) (T : Scree.Loom N) (h : Roof N x e l T)
    (k : D.roundZ ≤ (CSide m B).val) (hD : Decent K.top.clip q)
    (V : Skye.Orbit N) (hV : Rue.FleetS q.threshold V.1) :
    denZ (priceLaunch A β q f r N) D T V =
      (((priceRep K.top.clip q β (pricePackets SU.group (More N) f r K.top.clip q β)).eval V.1
        : ℝ) : ℂ) • changeM (m:=m) D (T V) babyM := by
  have hz : IsStarProjection (spar K.j babyM (T V)) :=
    (D.broadness _ k _).projection _ (h.paid V)
  rw [denZ,priceLaunch_betaL,← Complex.ofReal_exp,
    show (priceLaunch A β q f r N).J = vanilla N from rfl,Vale.curtain D l T h k]
  exact priceTank (spar K.j babyM (T V)) hz _ (priceLaunch_board A β q f r hD V hV) _

/-- Restore the constant of every Wilson face without dividing by the weight. -/
theorem price_denZ_wilson (A : Gold K P R W) (β : ℝ) (q : BudgetPoint) (f r : ℝ → ℝ)
    (D : Grasp U B e) (T : Scree.Loom N) (h : Roof N x e l T)
    (k : D.roundZ ≤ (CSide m B).val) (hD : Decent K.top.clip q)
    (V : Skye.Orbit N) (hV : Rue.FleetS q.threshold V.1)
    (Y : GaugeField (More N)) (hy : V.1 = ConnectedCutoff.portLinks Y)
    {w : SU2 → ℝ} {d : ℝ} (hw : IsCutoff w)
    (hr : ∀ g : SU2, r (size g ^ 2) = Real.exp (d/2 * size g ^ 2) * w g / w 1)
    (hf : ∀ g, size g ≤ q.threshold → 0 < w g ∧ f (size g ^ 2) =
      Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2) :
    (((Real.exp (β-d) * w 1) ^ Fintype.card (WilsonStartup.Cell (More N)) : ℝ) : ℂ) •
      denZ (priceLaunch A β q f r N) D T V =
    ((wilsonWeight (β-d) w Y : ℝ) : ℂ) • changeM (m:=m) D (T V) babyM := by
  rw [price_denZ A β q f r D T h k hD V hV,smul_smul,← Complex.ofReal_mul,
    hy,← price_eval Y hw hD β hr hf]

end
end Paper.Occupied
end

section
/-! ### One late-scale launch at every fermion tariff and every lattice period -/
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 24000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.CF.Cube YM.CF.Vale YM.CF.Thera
open YM.CF.Paige YM.CF.Vale.Grace YM.CF.Skye YM.CF.Scree YM.CF.Spire YM.CF.Peaks
open Filter ConnectedCutoff YM.WilsonStartup YM.WilsonStartup.Start
open scoped ContDiff Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section

variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ : ℝ} {B : Side} {U : Grasp V.U B δ}

theorem priceInk_vacuum {n : Side} {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (c : ℝ) (X : Scree.Hub n) : priceInk f c X 1 = 0 := by
  simp [priceInk_scalar,priceCorrection,priceFace,face_one,hf0,residual_one]

theorem price_covered (W : GivenX V U) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ i : ℕ in atTop, ∀ (n : ℕ) (T : Month x 1 6 2 n V W),
      6 ≤ (T.a (i+1)).B := by
  have hpos : 0 < billX R.L := mul_pos (Gauge.slopeConstant_pos yet_one)
    (Real.log_pos (by exact_mod_cast (show 1 < R.L.val from lt_of_lt_of_le (by decide) R.coarse)))
  have hle : ∀ᶠ j : ℕ in atTop, billX R.L * j ≤ hat R.L x j :=
    Eventually.of_forall fun j => by rw [mul_comm]; exact le_add_of_nonneg_left hx.le
  have ht := (tendsto_atTop_mono' atTop hle
    (tendsto_natCast_atTop_atTop.const_mul_atTop hpos)).comp (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually (Real.tendsto_log_atTop.eventually
    (Timing.nballs.eventually_ge_atTop 6))] with i hi
  intro n T
  rw [(T.boot (i+1)).2.1]
  exact hi

theorem price_all_small (W : GivenX V U) {w : SU2 → ℝ} (hw : IsCutoff w)
    {x : ℝ} (hx : 0 < x) (hD : K.top.clip.direct ≤ 1) :
    ∃ (d : ℝ) (f r : ℝ → ℝ), matchedShift w d ∧ ContDiff ℝ ∞ f ∧ f 0 = 0 ∧
      _root_.deriv f 0 = 0 ∧ Continuous r ∧
      (∀ g : SU2, r (size g ^ 2) = Real.exp (d/2 * size g ^ 2) * w g / w 1) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop,
    ∀ (n : ℕ) (T : Month x 1 6 2 n V W) (b : ℝ), matchedX (hat R.L x (i+1)) b →
      let a := T.a (i+1)
      let D := K.top.clip
      let u := ε * meshSmallness R.L x i
      Decent D a ∧
      (∀ g : SU2, size g ≤ a.threshold → 0 < w g ∧ f (size g ^ 2) =
        Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2) ∧
      ∀ (m : Side) (h : ℝ) (Q : Sweep m → Prop),
        IncX Q (priceInk f (b*(1-D.direct))) a h u ∧
        Dark Q (priceFuel r D a b) a h u ∧
        (∀ j M, Scree.Standard a (priceInk (n:=m) f (b*(1-D.direct))) j M) ∧
        (∀ X : Scree.Hub m, priceInk f (b*(1-D.direct)) X 1 = 0) := by
  obtain ⟨d,f,hd,hf,hf0,hf1,hi⟩ := price_inc_small W hw hx hD
  obtain ⟨r,M,hr,hM,hv,hrw⟩ := price_profile hw d
  refine ⟨d,f,r,hd,hf,hf0,hf1,hr,hrw,fun ε he => ?_⟩
  filter_upwards [hi ε he,price_covered W hx,price_loan_month W hx hD M he] with i hI ha hL
  intro n T b hb
  obtain ⟨hg,he⟩ := hI n T b hb
  obtain ⟨hdec,σ,κ,γ,hl,hc,_,_,hk⟩ := hL n T
  refine ⟨hdec,hg,fun m h Q => ⟨he m h Q,?_,priceInk_standard m _ hf hf0 hf1 _,
    priceInk_vacuum hf0 _⟩⟩
  apply priceFuel_dark
  exact ⟨priceFare (T.a (i+1)) σ,fun X =>
    priceRail_press hr hdec (ha n T) hM hv hl hc hb.1 X h,
    fun y => (priceFare_sum hl.packets y).trans hk⟩

end
end Paper.Occupied
end
end

section
/-! Fixed plaquette regulators for every positive support bound.
The plateau is normalized at the identity. The separate Haar construction
normalizes the L² norm of the bump and the value of its autocorrelation at one.
The trace extension at two is kept explicit for the autocorrelation. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Paper.Occupied
open ConnectedCutoff Matrix MeasureTheory Filter
open scoped ContDiff Matrix.Norms.L2Operator ComplexOrder Topology

variable {δ : ℝ}

/-- The unit plateau has a fixed inner collar independent of the lattice
period, the coupling and the running cut. -/
theorem price_support_flat (hδ : 0 < δ) :
    ∃ w : SU2 → ℝ, IsCutoff w ∧ (∀ g, δ < size g → w g = 0) ∧
      w 1 = 1 ∧ (∀ g, size g ≤ min δ (1/1000) / 2 → w g = 1) ∧ FiniteLaw w := by
  have hp : 0 < min δ (1/1000) := lt_min hδ (by norm_num)
  obtain ⟨w,hw,hs,hf⟩ := plateau_exists hp (min_le_right _ _)
  refine ⟨w,hw,fun g hg => ?_,hf 1 ?_,hf,smooth_finite_law hw⟩
  · by_contra hn
    exact hg.not_ge ((hs g hn).trans (min_le_left _ _))
  · simpa [size] using (half_pos hp).le

theorem price_support (hδ : 0 < δ) :
    ∃ w : SU2 → ℝ, IsCutoff w ∧ ∀ g, δ < size g → w g = 0 := by
  obtain ⟨w,hw,hs,_⟩ := price_support_flat hδ
  exact ⟨w,hw,hs⟩

/-- The two-point test with coefficients (1,-1) bounds the normalized kernel. -/
theorem price_gram_le_one {w : SU2 → ℝ} (hw : Continuous w)
    (h1 : haarGram w 1 = 1) (g : SU2) : haarGram w g ≤ 1 := by
  have h := (Complex.le_def.mp
    (haarGram_positive_type hw ![(1 : SU2),g] ![(1 : ℂ),-1])).1
  simp [Fin.sum_univ_two,haarGram_inv,h1] at h
  linarith

/-- The same radius controls both the smooth trace bump and its positive-type
plaquette autocorrelation. The Wilson factor preserves positive type for every
nonnegative coupling. Both laws have a nonzero finite-volume vacuum. -/
theorem price_support_gram (hδ : 0 < δ) :
    ∃ w : SU2 → ℝ, IsCutoff w ∧ (∀ g, δ < size g → w g = 0) ∧
      (∀ g, w g ≠ 0 → size g ≤ min δ (1/1000) / 2) ∧
      (∫ g, w g ^ 2 ∂haar) = 1 ∧ haarGram w 1 = 1 ∧
      (∀ g, δ < size g → haarGram w g = 0) ∧
      (∀ g, 0 ≤ haarGram w g ∧ haarGram w g ≤ 1) ∧
      Continuous (haarGram w) ∧
      (∀ g k, haarGram w (k*g*k⁻¹) = haarGram w g) ∧
      (∃ H : Matrix (Fin 2) (Fin 2) ℂ → ℝ, ContDiff ℝ ∞ H ∧
        ∀ g : SU2, haarGram w g = H g.val) ∧
      (∀ (ι : Type) [Fintype ι] (g : ι → SU2) (v : ι → ℂ),
        0 ≤ ∑ i, ∑ j, star (v i) * v j * (haarGram w ((g i)⁻¹ * g j) : ℂ)) ∧
      (∀ β : ℝ, 0 ≤ β → ∀ (ι : Type) [Fintype ι] (g : ι → SU2) (v : ι → ℂ),
        0 ≤ ∑ i, ∑ j, star (v i) * v j *
          ((Real.exp (β/2 * (trace ((g i)⁻¹ * g j).val).re) *
            haarGram w ((g i)⁻¹ * g j) : ℝ) : ℂ)) ∧
      FiniteLaw w ∧ FiniteLaw (haarGram w) ∧
      (∃ f : ℝ → ℝ, Continuous f ∧ ContDiffOn ℝ ∞ f (Set.Iio 2) ∧
        (∀ g, haarGram w g = f (trace g.val).re) ∧
        (IsCutoff (haarGram w) ↔ ∃ F : ℝ → ℝ,
          ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝[≤] (2:ℝ)] f)) := by
  let r := min δ (1/1000)
  have hp : 0 < r := lt_min hδ (by norm_num)
  have hr : r ≤ 1/1000 := min_le_right _ _
  have hd : r ≤ δ := min_le_left _ _
  let w := unitBump r
  obtain ⟨hw,hs,h1⟩ := unitBump_cutoff hp hr
  have hv (g : SU2) (hg : δ < size g) : w g = 0 := by
    by_contra hn
    exact hg.not_ge ((hs g hn).trans ((half_le_self hp.le).trans hd))
  have hz (g : SU2) (hg : δ < size g) : haarGram w g = 0 := by
    by_contra hn
    have h := haarGram_small hs g hn
    linarith only [hg,h,hd]
  have hn : (∫ g, w g ^ 2 ∂haar) = 1 := by
    simpa only [w,haarGram,inv_one,one_mul,sq] using h1
  refine ⟨w,hw,hv,hs,hn,h1,hz,
    fun g => ⟨haarGram_nonneg hw.nonneg g,price_gram_le_one hw.continuous h1 g⟩,
    haarGram_continuous hw.continuous,haarGram_class hw.classFunction,
    haarGram_smooth_matrix hw,?_,?_,smooth_finite_law hw,gram_finite_law hp hr,
    haarGram_trace_endpoint hw (fun g hg => (hs g hg).trans (by linarith only [hr]))⟩
  · intro ι hi g v
    exact haarGram_positive_type hw.continuous g v
  · intro β hβ ι hi g v
    exact haarGram_wilson hw.continuous hβ g v

end Paper.Occupied
end
end

section
/-! Uniqueness of the inverse coupling shift on the physical SU(2) group.
A fixed flat regulator leaves the prescribed inverse coupling unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Paper.Occupied
open ConnectedCutoff
open scoped Matrix.Norms.L2Operator

variable {w : SU2 → ℝ} {d d' r : ℝ}

/-- Every sufficiently small positive value of the squared chord is attained. -/
private theorem price_size_sq {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ g : SU2, size g ^ 2 = s := by
  have he : 3 * (Real.sqrt s / 3) = Real.sqrt s := by ring
  have hu : 3 * (Real.sqrt s / 3) ≤ 2 := by
    rw [he]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hs']⟩
  obtain ⟨g,hg⟩ := hidden_radius (t:=Real.sqrt s / 3) (by positivity) hu
  exact ⟨g,by rw [hg,he,Real.sq_sqrt hs.le]⟩

private theorem matchedShift_le (hd : matchedShift w d) (hd' : matchedShift w d') :
    d ≤ d' := by
  by_contra! h
  obtain ⟨C,δ,hC,hδ,hm⟩ := hd
  obtain ⟨C',δ',hC',hδ',hm'⟩ := hd'
  have hp : 0 < 2 * (C + C' + 1) := by positivity
  have ht : 0 < (d - d') / (2 * (C + C' + 1)) := div_pos (sub_pos.mpr h) hp
  obtain ⟨s,hs,hu⟩ := exists_between (lt_min (lt_min hδ hδ') (lt_min zero_lt_one ht))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu
  obtain ⟨hg₁,hg₂⟩ := lt_min_iff.mp h₁
  obtain ⟨hs',hsmall⟩ := lt_min_iff.mp h₂
  obtain ⟨g,hg⟩ := price_size_sq hs hs'
  have hf : size g ^ 4 = s ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide,pow_mul,hg]
  have hupper := (abs_le.mp (hm g (by rwa [hg])).2).2
  have hlower := (abs_le.mp (hm' g (by rwa [hg])).2).1
  rw [hg,hf] at hupper hlower
  have hgap := mul_lt_mul_of_pos_right ((lt_div_iff₀ hp).mp hsmall) hs
  linarith only [hupper,hlower,hgap,sq_nonneg s]

theorem matchedShift_unique (hd : matchedShift w d) (hd' : matchedShift w d') :
    d = d' :=
  le_antisymm (matchedShift_le hd hd') (matchedShift_le hd' hd)

theorem matchedShift_existsUnique (hw : IsCutoff w) : ∃! d : ℝ, matchedShift w d := by
  obtain ⟨d,hd⟩ := core_log_shift hw
  exact ⟨d,hd,fun _ hd' => matchedShift_unique hd' hd⟩

theorem matchedShift_flat (hr : 0 < r) (hw : ∀ g, size g ≤ r → w g = 1) :
    matchedShift w 0 := by
  refine ⟨0,r ^ 2,le_rfl,sq_pos_of_pos hr,fun g hg => ?_⟩
  have hs : size g ≤ r := by nlinarith
  have h1 : w 1 = 1 := hw 1 (by simpa [size] using hr.le)
  simp [hw g hs,h1]

theorem matchedShift_eq_zero (hr : 0 < r) (hw : ∀ g, size g ≤ r → w g = 1)
    (hd : matchedShift w d) : d = 0 :=
  matchedShift_unique hd (matchedShift_flat hr hw)

theorem price_support_zero {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : SU2 → ℝ, IsCutoff w ∧ (∀ g, δ < size g → w g = 0) ∧
      w 1 = 1 ∧ (∀ g, size g ≤ min δ (1/1000) / 2 → w g = 1) ∧
      FiniteLaw w ∧ matchedShift w 0 ∧ ∀ d : ℝ, matchedShift w d → d = 0 := by
  obtain ⟨u,hu,hs,h1,hf,hl⟩ := price_support_flat hδ
  have hr : 0 < min δ (1/1000) / 2 := half_pos (lt_min hδ (by norm_num))
  exact ⟨u,hu,hs,h1,hf,hl,matchedShift_flat hr hf,fun _ => matchedShift_eq_zero hr hf⟩

end Paper.Occupied
end

section
/-! Remove the initial smoothing on the support of the fixed Wilson weight. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000

namespace Paper.Occupied
open YM YM.Lattice YM.RG YM.Wilson YM.WilsonStartup MeasureTheory ConnectedCutoff
open YM.CF YM.CF.Cube YM.CF.Dial YM.CF.Tulip YM.CF.Paige YM.CF.Spire
open YM.CF.Skye YM.CF.Scree YM.CF.Vale
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
attribute [local instance] opCStarAlgebra
noncomputable section

variable {n : Side} {x e : ℝ} {l : ℕ} {w : SU2 → ℝ}

/-- Only the flags at the smoothing radius must vanish. -/
theorem price_weight_no_flags (hs : ∀ g : SU2, x < size g → w g = 0)
    {β : ℝ} (Y : GaugeField n) (hY : wilsonWeight β w Y ≠ 0) :
    RG.flags x (portLinks Y) = ∅ := by
  apply (price_no_flags x (portLinks Y)).mpr
  intro p
  rw [port_face_chord]
  apply le_of_not_gt
  intro hp
  apply hY
  rw [price_wilson_faces]
  refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
  rw [hiddenWeight,hs _ hp,mul_zero]

theorem price_roof_identity {T : Scree.Loom n} (h : Roof n x e l T)
    (V : Skye.Orbit n) (Y : GaugeField (More n)) (hy : V.1 = portLinks Y)
    (hs : ∀ g : SU2, x < size g → w g = 0) {β : ℝ} (hY : wilsonWeight β w Y ≠ 0) :
    T V = V.1 := by
  have hz : RG.flags x V.1 = ∅ := by
    rw [hy]
    exact price_weight_no_flags hs Y hY
  exact funext fun i => h.lamp V.1 V.2 i (by simp [hz])

/-- Pointwise for every orbit, including threshold walls and zeros of the weight. -/
theorem price_unsmoothed {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (F : Pane n → E) {T : Scree.Loom n} (h : Roof n x e l T)
    (V : Skye.Orbit n) (Y : GaugeField (More n)) (hy : V.1 = portLinks Y)
    (β : ℝ) (hs : ∀ g : SU2, x < size g → w g = 0) :
    (wilsonWeight β w Y : ℂ) • F (T V) = (wilsonWeight β w Y : ℂ) • F V.1 := by
  by_cases hY : wilsonWeight β w Y = 0
  · rw [hY,Complex.ofReal_zero,zero_smul,zero_smul]
  · rw [price_roof_identity h V Y hy hs hY]

variable {K : Pressure.Teller SU.group} {P : RG.Patch} {R : Precision.ChartRatio SU.group}
  {W : Hom.Postal} {m B : Side} {U : Pricing K.j P.L P.odd_side (Vault.Thread K.j)}

local notation "N" => (CSide m B)

/-- Restore the physical field in the Wilson readout. No restriction is
placed on the set of forced packets at the running scale. -/
theorem price_denZ_unsmoothed (A : Gold K P R W) (β : ℝ) (q : BudgetPoint) (f r : ℝ → ℝ)
    (D : Grasp U B e) (T : Scree.Loom N) (h : Roof N x e l T)
    (k : D.roundZ ≤ (CSide m B).val) (hD : Decent K.top.clip q)
    (V : Skye.Orbit N) (hV : Rue.FleetS q.threshold V.1)
    (Y : GaugeField (More N)) (hy : V.1 = portLinks Y)
    {d : ℝ} (hw : IsCutoff w)
    (hr : ∀ g : SU2, r (size g ^ 2) = Real.exp (d/2 * size g ^ 2) * w g / w 1)
    (hf : ∀ g, size g ≤ q.threshold → 0 < w g ∧ f (size g ^ 2) =
      Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2)
    (hs : ∀ g : SU2, x < size g → w g = 0) :
    (((Real.exp (β-d) * w 1) ^ Fintype.card (WilsonStartup.Cell (More N)) : ℝ) : ℂ) •
      denZ (priceLaunch A β q f r N) D T V =
    ((wilsonWeight (β-d) w Y : ℝ) : ℂ) • changeM (m:=m) D V.1 babyM := by
  refine (price_denZ_wilson A β q f r D T h k hD V hV Y hy hw hr hf).trans ?_
  exact price_unsmoothed (fun Z : Pane N => changeM (m:=m) D Z babyM) h V Y hy (β-d) hs

end
end Paper.Occupied
end

section
/-! ## From the launch density on regular orbits to the physical sea integral

The constant multiplying the initial density is common to all insertions.
It is carried through integration, including the vacuum. Its nonvanishing
then follows from the physical vacuum integral.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 24000
set_option maxRecDepth 7000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson MeasureTheory
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open ConnectedCutoff
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder

variable {n m B L : Side} {j : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)}
variable {δ t β c : ℝ} {w : SU2 → ℝ}

theorem price_read_port (V : Orbit n) : V.1 = portLinks (readLinks V) := rfl

theorem price_fleet_ae (n : Side) (ht : Rue.IsleB SU.group t) :
    ∀ᵐ V : Orbit n ∂integrationLaw n, Rue.FleetS t V.1 :=
  (measurePreserving_fst (μ:=prior SU.group (More n)) (ν:=depot n)).quasiMeasurePreserving.ae
    (ht _)

theorem price_fleet_congr {E : Type*} {f g : Orbit n → E} (ht : Rue.IsleB SU.group t)
    (he : ∀ V : Orbit n, Rue.FleetS t V.1 → f V = g V) :
    f =ᵐ[integrationLaw n] g := by
  filter_upwards [price_fleet_ae n ht] with V hV
  exact he V hV

variable (D : Grasp Y B δ)

/-- Lift a vector identity without imposing any regularity on the integrand. -/
theorem price_recovery_ae {v : OrbitVector (CSide m B)} (ht : Rue.IsleB SU.group t)
    (he : ∀ V : Orbit (CSide m B), Rue.FleetS t V.1 →
      (c : ℂ) • v V = (wilsonWeight β w (readLinks V) : ℂ) •
          changeM (m:=m) D V.1 Vale.babyM) :
    (fun V => (c : ℂ) • v V) =ᵐ[integrationLaw (CSide m B)]
      (fun V => (wilsonWeight β w (readLinks V) : ℂ) •
          changeM (m:=m) D V.1 Vale.babyM) :=
  price_fleet_congr ht he

def priceMark (m B : Side) (O : GaugeField (Domain m B) → Grassmann (mid m B))
    (v : OrbitVector (mid m B)) : OrbitVector (mid m B) :=
  fun V => mark (northZ m B) (opposite _) (O (readLinks V)) (v V)

theorem priceMark_one (v : OrbitVector (CSide m B)) : priceMark m B (fun _ => 1) v = v := by
  funext V
  exact mark_one _ _ _

variable {v : OrbitVector (CSide m B)} (k : D.roundZ ≤ (CSide m B).val)
    (hg : ∀ V : Orbit (CSide m B), wilsonWeight β w (readLinks V) ≠ 0 → Guard V.1 δ)
    (he : (fun V => (c : ℂ) • v V) =ᵐ[integrationLaw (CSide m B)]
      (fun V => (wilsonWeight β w (readLinks V) : ℂ) •
          changeM (m:=m) D V.1 Vale.babyM))

include k hg he

/-- The bra, ket, cut and ordered source are the ones used by the target. -/
theorem price_mark_ae (O : GaugeField (Domain m B) → Grassmann (CSide m B)) :
    (fun V => (c : ℂ) * beamZ (CSide m B) (priceMark m B O v V)) =ᵐ[integrationLaw (CSide m B)]
      (fun V => seaDensity β w O (readLinks V)) := by
  filter_upwards [he] with V hV
  change (c : ℂ) • v V = (wilsonWeight β w (readLinks V) : ℂ) •
      changeM (m:=m) D V.1 Vale.babyM at hV
  change (c : ℂ) * inner ℂ (mateK (CSide m B))
      (mark (northZ m B) (opposite (CSide m B)) (O (readLinks V)) (v V)) = _
  calc
    _ = inner ℂ (mateK (CSide m B))
          (mark (northZ m B) (opposite (CSide m B)) (O (readLinks V)) ((c : ℂ) • v V)) := by
        rw [mark_inner,mark_inner,coordinates_smul,map_smul,inner_smul_right]
    _ = seaDensity β w O (readLinks V) := by
        rw [hV,mark_inner,coordinates_smul,map_smul,inner_smul_right,seaDensity]
        by_cases hz : wilsonWeight β w (readLinks V) = 0
        · simp only [hz,Complex.ofReal_zero,zero_mul]
        have hx : coordinates (northZ m B) (opposite (CSide m B))
            (changeM (m:=m) D V.1 Vale.babyM) =
            filled (physicalP (opposite (CSide m B)) (fermionLinks (readLinks V))) (physicalJ (CSide m B)) :=
          coordinates_changeM D (readLinks V) k (hg V hz) _
        rw [coordinates_ref,hx,amplitude]

variable (hw : IsCutoff w)
include hw

theorem price_mark_integral {O : GaugeField (Domain m B) → Grassmann (CSide m B)} (hO : Tame O) :
    Integrable (fun V => (c : ℂ) * beamZ (CSide m B) (priceMark m B O v V)) (integrationLaw (CSide m B)) ∧
    (c : ℂ) * orbitValue (priceMark m B O v) = latticeIntegral β w O / massIntegral (CSide m B) := by
  have h := price_mark_ae D k hg he O
  have hm := read_links_preserve (CSide m B)
  have hi := (sea_smooth β hw hO).1
  have hreg := ((step03 (N:=(CSide m B))).2.2.1 β w hw).1
  refine ⟨((hm.integrable_comp hi.aestronglyMeasurable).mpr hi).congr h.symm,?_⟩
  change (c : ℂ) * (∫ V, beamZ (CSide m B) (priceMark m B O v V) ∂integrationLaw (CSide m B)) = _
  rw [← integral_const_mul,integral_congr_ae h,← sea_integral hreg O,← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable
    (show AEStronglyMeasurable (seaDensity β w O) _ from
      by rw [hm.map_eq]; exact hi.aestronglyMeasurable)).symm

theorem price_vacuum_integral :
    (c : ℂ) * orbitValue v = latticeIntegral (N:=(CSide m B)) β w (fun _ => 1) / massIntegral (CSide m B) ∧
    (c : ℂ) ≠ 0 ∧ orbitValue v ≠ 0 := by
  have hO : Tame (fun _ : GaugeField (Domain m B) => (1 : Grassmann (CSide m B))) := tame_const _
  have h := (price_mark_integral D k hg he hw hO).2
  rw [priceMark_one] at h
  have hn := (sea_smooth β hw hO).2
  rw [sea_integral (((step03 (N:=(CSide m B))).2.2.1 β w hw).1),← h] at hn
  exact ⟨h,left_ne_zero_of_mul hn,right_ne_zero_of_mul hn⟩

theorem price_mark_expectation {O : GaugeField (Domain m B) → Grassmann (CSide m B)} (hO : Tame O) :
    orbitValue (priceMark m B O v) / orbitValue v = expectation β w O := by
  obtain ⟨hz,hc,_⟩ := price_vacuum_integral D k hg he hw
  rw [← mul_div_mul_left _ _ hc,(price_mark_integral D k hg he hw hO).2,hz,
    div_div_div_cancel_right₀ mass_ne]
  rfl

end
end Paper.Occupied
end

section
/-! Remove the initial smoothing on the support of the fixed Wilson weight. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000

namespace Paper.Occupied
open YM.CF.Peaks
open YM YM.Lattice YM.RG YM.Wilson YM.WilsonStartup MeasureTheory ConnectedCutoff
open YM.CF YM.CF.Cube YM.CF.Dial YM.CF.Tulip YM.CF.Paige YM.CF.Spire
open YM.CF.Skye YM.CF.Scree YM.CF.Vale
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
attribute [local instance] opCStarAlgebra
noncomputable section

variable {n : Side} {x e : ℝ} {l : ℕ} {w : SU2 → ℝ}


variable {K : Pressure.Teller SU.group} {P : RG.Patch} {R : Precision.ChartRatio SU.group}
  {V : Grace K P R} {m B : Side}

/-- The sea constant is retained in the undivided Wilson functional. -/
theorem price_physical (D : Grasp V.U B e) (β : ℝ) (q : BudgetPoint) (f r : ℝ → ℝ)
    {T : Scree.Loom (CSide m B)} (h : Roof (CSide m B) x e l T)
    (k : D.roundZ ≤ (CSide m B).val) (hD : Decent K.top.clip q)
    (hq : Rue.IsleB SU.group q.threshold) {d : ℝ} (hw : IsCutoff w)
    (hr : ∀ g : SU2, r (size g ^ 2) = Real.exp (d/2 * size g ^ 2) * w g / w 1)
    (hf : ∀ g, size g ≤ q.threshold → 0 < w g ∧ f (size g ^ 2) =
      Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2)
    (hs : ∀ g : SU2, x < size g → w g = 0) :
    let A := priceLaunch V.L β q f r (CSide m B)
    let c := (Real.exp (β-d) * w 1) ^ Fintype.card (WilsonStartup.Cell (More (CSide m B)))
    (c : ℂ) * partitionZ A D T =
      latticeIntegral (N:=(CSide m B)) (β-d) w (fun _ => 1) / massIntegral (CSide m B) ∧
    partitionZ A D T ≠ 0 ∧
    ∀ (O : GaugeField (Domain m B) → Grassmann (CSide m B)), Tame O →
      let v := priceMark m B O (denZ A D T)
      Integrable (fun X => (c : ℂ) * beamZ (CSide m B) (v X)) (city (CSide m B)) ∧
      (c : ℂ) * orbitValue v = latticeIntegral (β-d) w O / massIntegral (CSide m B) ∧
      orbitValue v / partitionZ A D T = expectation (β-d) w O := by
  let A := priceLaunch V.L β q f r (CSide m B)
  let c := (Real.exp (β-d) * w 1) ^ Fintype.card (WilsonStartup.Cell (More (CSide m B)))
  have hv : (fun X => (c : ℂ) • denZ A D T X) =ᵐ[integrationLaw (CSide m B)]
      (fun X => (wilsonWeight (β-d) w (readLinks X) : ℂ) •
          changeM (m:=m) D X.1 Vale.babyM) :=
    price_recovery_ae D (v:=denZ A D T) hq fun X hX =>
      price_denZ_unsmoothed V.L β q f r D T h k hD X hX (readLinks X)
        (price_read_port X) hw hr hf hs
  have hg (X : Orbit (CSide m B)) (hX : wilsonWeight (β-d) w (readLinks X) ≠ 0) :
      Guard X.1 e := by
    have hh := h.paid X
    rwa [price_roof_identity h X (readLinks X) (price_read_port X) hs hX] at hh
  obtain ⟨hz,_,hn⟩ := price_vacuum_integral D k hg hv hw
  refine ⟨hz,hn,fun O hO => ?_⟩
  obtain ⟨hi,he⟩ := price_mark_integral D k hg hv hw hO
  exact ⟨hi,he,price_mark_expectation D k hg hv hw hO⟩

end
end Paper.Occupied
end

section
/-! ## A fixed smooth Wilson law with the original bare inverse coupling

The cutoff precedes the choice of the prescribed coupling, the depth, the
period, the running thresholds, and every source. Only the regularity of the
running wall for the Haar law is used in passing to the integral.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 24000
set_option maxRecDepth 7000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.CF.Cube YM.CF.Vale YM.CF.Thera
open YM.CF.Paige YM.CF.Vale.Grace YM.CF.Skye YM.CF.Scree YM.CF.Spire YM.CF.Peaks
open YM.CF.Tulip Filter ConnectedCutoff YM.WilsonStartup YM.WilsonStartup.Start MeasureTheory
open scoped ContDiff Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section

variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ ρ : ℝ} {B : Side} {U : Grasp V.U B δ}

theorem price_fixed (W : GivenX V U) (hρ : 0 < ρ) (hD : K.top.clip.direct ≤ 1) :
    ∃ w : SU2 → ℝ, IsCutoff w ∧ w 1 = 1 ∧ (∀ g, ρ < size g → w g = 0) ∧
      matchedShift w 0 ∧
    ∀ x : ℝ, 0 < x → ∃ f r : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f 0 = 0 ∧
      _root_.deriv f 0 = 0 ∧ Continuous r ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop,
    ∀ (n : ℕ) (T : Month x 1 6 2 n V W) (b : ℝ), matchedX (hat R.L x (i+1)) b →
    ∀ (m : Side) (l : ℕ) (S : Scree.Loom (CSide m B)),
      let a := T.a (i+1)
      let A := priceLaunch V.L b a f r (CSide m B)
      let u := ε * meshSmallness R.L x i
      let c := Real.exp b ^ Fintype.card (WilsonStartup.Cell (Domain m B))
      (∀ (h : ℝ) (Q : Sweep (CSide m B) → Prop),
        IncX Q A.F a h u ∧ Dark Q A.K a h u) ∧
      (∀ j M, Scree.Standard a A.F j M) ∧
      (∀ X : Scree.Hub (CSide m B), A.F X 1 = 0) ∧
      (Roof (CSide m B) ρ δ l S → U.roundZ ≤ (CSide m B).val →
        Rue.IsleB SU.group a.threshold →
        (c : ℂ) * partitionZ A U S =
          latticeIntegral (N:=CSide m B) b w (fun _ => 1) / massIntegral (CSide m B) ∧
        partitionZ A U S ≠ 0 ∧
        ∀ (O : GaugeField (Domain m B) → Grassmann (CSide m B)), Tame O →
          let v := priceMark m B O (denZ A U S)
          Integrable (fun X => (c : ℂ) * beamZ (CSide m B) (v X)) (city (CSide m B)) ∧
          (c : ℂ) * orbitValue v = latticeIntegral b w O / massIntegral (CSide m B) ∧
          orbitValue v / partitionZ A U S = expectation b w O) := by
  obtain ⟨w,hw,hs,h1,_,_,hd,hu⟩ := price_support_zero hρ
  refine ⟨w,hw,h1,hs,hd,fun x hx => ?_⟩
  obtain ⟨d,f,r,hd',hf,hf0,hf1,hr,hrw,h⟩ := price_all_small W hw hx hD
  have hz := hu d hd'
  subst d
  refine ⟨f,r,hf,hf0,hf1,hr,fun ε he => ?_⟩
  filter_upwards [h ε he] with i hi
  intro n T b hb m l S
  obtain ⟨ha,hg,hk⟩ := hi n T b hb
  refine ⟨fun y Q => ⟨(hk (CSide m B) y Q).1,(hk (CSide m B) y Q).2.1⟩,
    (hk (CSide m B) 0 (fun _ => True)).2.2.1,
    (hk (CSide m B) 0 (fun _ => True)).2.2.2,fun hS k hq => ?_⟩
  simpa only [sub_zero,h1,mul_one] using price_physical U b (T.a (i+1)) f r hS k ha hq hw hrw hg hs

end
end Paper.Occupied
end

section
/-! Bounded measurable initial vectors for the fixed smooth Wilson cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 24000
set_option maxRecDepth 7000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson MeasureTheory
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open ConnectedCutoff
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder

variable {m B L : Side} {j l : ℕ} {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)}
  {δ ρ : ℝ} {w : SU2 → ℝ}

def priceRaw (D : Grasp Y B δ) (β : ℝ) (w : SU2 → ℝ) : OrbitVector (CSide m B) :=
  fun V => (wilsonWeight β w (readLinks V) : ℂ) • changeM (m:=m) D V.1 Vale.babyM

variable (D : Grasp Y B δ) (β : ℝ)

/-- The hard collar can be inserted at the support radius with zero auxiliary coupling. -/
theorem priceRaw_bare (clip : RG.Clip) (hs : ∀ g : SU2, ρ < size g → w g = 0)
    (V : Orbit (CSide m B)) :
    priceRaw D β w V = (wilsonWeight β w (readLinks V) : ℂ) •
      bareVector (a:=m) D clip 0 ρ (portLinks (readLinks V)) := by
  by_cases hz : wilsonWeight β w (readLinks V) = 0
  · simp only [priceRaw,hz,Complex.ofReal_zero,zero_smul]
  have hp := (price_no_flags ρ (portLinks (readLinks V))).mp
    (price_weight_no_flags hs (readLinks V) hz)
  change (wilsonWeight β w (readLinks V) : ℂ) •
    changeM (m:=m) D (portLinks (readLinks V)) firstM = _
  rw [bareVector,if_pos hp,zero_mul,Complex.ofReal_zero,neg_zero,Complex.exp_zero,one_smul]

theorem priceMark_raw_eq (clip : RG.Clip) (hs : ∀ g : SU2, ρ < size g → w g = 0)
    (O : GaugeField (Domain m B) → Grassmann (CSide m B)) :
    priceMark m B O (priceRaw D β w) = fun V =>
      (wilsonWeight β w (readLinks V) : ℂ) • orbitMark D clip 0 O ρ V := by
  funext V
  rw [priceMark,priceRaw_bare D β clip hs V,orbitMark,initialMark]
  simp only [mark,map_smul]

variable {S : Scree.Loom (CSide m B)}

/-- The envelope is at fixed volume and includes the entire vector, before contraction. -/
theorem priceMark_raw_envelope (hw : IsCutoff w) (hs : ∀ g : SU2, ρ < size g → w g = 0)
    (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (h : Roof (CSide m B) ρ δ l S)
    (k : D.roundZ ≤ (CSide m B).val)
    {O : GaugeField (Domain m B) → Grassmann (CSide m B)} (hO : Tame O) :
    RG.Envelope (priceMark m B O (priceRaw D β w)) := by
  let clip : RG.Clip := ⟨1,1/32,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
  let q : RG.BudgetPoint := ⟨2,6,1,1,ρ,by decide,by decide,by norm_num,by decide,
    hρ,by linarith only [hρδ,D.baseY.2.1]⟩
  have hv : RG.Envelope (orbitMark D clip 0 O ρ) :=
    orbitMark_envelope (q:=q) D clip 0 h le_rfl hρδ le_rfl k hO
  have hc := tame_envelope (wilson_smooth (N:=Domain m B) β hw).tame
  obtain ⟨C,hC⟩ := hc.cost
  obtain ⟨K,hK⟩ := hv.cost
  rw [priceMark_raw_eq D β clip hs O]
  refine ⟨(hc.meas.comp (read_links_preserve (CSide m B)).measurable).smul hv.meas,C*K,fun V => ?_⟩
  rw [norm_smul]
  exact mul_le_mul (hC (readLinks V)) (hK V) (norm_nonneg _)
    ((norm_nonneg _).trans (hC (readLinks V)))

theorem priceRaw_envelope (hw : IsCutoff w) (hs : ∀ g : SU2, ρ < size g → w g = 0)
    (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (h : Roof (CSide m B) ρ δ l S)
    (k : D.roundZ ≤ (CSide m B).val) :
    RG.Envelope (priceRaw (m:=m) D β w) := by
  rw [← priceMark_one (m:=m) (B:=B) (priceRaw D β w)]
  exact priceMark_raw_envelope D β hw hs hρ hρδ h k (tame_const 1)

end
end Paper.Occupied
end

section
/-! ## Bounded real projections of the phase of a complex coupling -/
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 24000
namespace Paper.Occupied
open YM YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.WilsonStartup.Start
open YM.CF YM.CF.Cube YM.CF.Skye YM.CF.Scree YM.CF.Tulip YM.CF.Spire
open scoped Classical Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section

variable {n : Side} {D : Clip} {a : BudgetPoint} {r g : ℝ → ℝ}
variable {l σ κ γ b M : ℝ}

def pricePhase (g r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ) : ForceBudget n :=
  fun X U => priceScalar n
    (priceRail r D a b X U.1 * g (charge D a X.val.2 U.1))

theorem pricePhase_press (hg : Continuous g) (hg0 : ∀ t, |g t| ≤ 1) (hr : Continuous r) (hD : Decent D a) (ha : 6 ≤ a.B)
    (hM : 0 ≤ M) (hv : ∀ g : SU.group.El, |r (SU.group.chord g ^ 2)| ≤ Real.exp M)
    (h : Loan a l σ κ γ) (hc : 24*M ≤ κ) (hb : l ≤ b)
    (X : Scree.Force n) (q : ℝ) :
    ForceB a X (pricePhase g r D a b X) q (priceFare a σ X) := by
  by_cases hX : priceEligible a X
  · have hs := hX.2.1
    refine priceScalar_force a X (fun V => priceRail r D a b X V * g (charge D a X.val.2 V)) q ?_ ?_ ?_ ?_ ?_
      ?_ ?_
    · intro V W he
      rw [hs] at he
      simp only [priceRail,priceLive_local r hD ha b X.val.2 V W he,price_charge_local hD ha X.val.2 V W he]
    · intro k V
      simp only [priceRail,priceLive_gauge r D a b X.val.2 k V,charge_gauge]
    · simp only [priceRail,if_pos hX]
      exact (measurable_const.mul (priceLive_meas hr D a b X.val.2)).mul
        (hg.measurable.comp (charge_measurable ..))
    · rw [hs]
      exact price_inspected_subset hD.radius _
    · intro V hV
      rw [priceRail,if_pos hX] at hV
      exact priceLive_protect r D a b _ V (right_ne_zero_of_mul (left_ne_zero_of_mul hV))
    · intro V z
      have hv : Agrees (region a X.val.2) (RG.increment V (openG a X.val.2 z)) V :=
        agrees_mono (price_openG_agrees hD.radius X.val.2 V z) (fun _ hx => Finset.mem_union_left _ hx)
      rw [priceRail_frozen r hD ha b X V z,price_charge_local hD ha X.val.2 _ _ hv]
    intro V
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hg0 _)).trans ?_
    rw [priceRail,priceFare,if_pos hX,if_pos hX,abs_mul,abs_of_nonneg (by positivity :
      0 ≤ (X.val.2.card:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (priceLive_bound hD hM hv h hc hb _ _) (by positivity)
  have hzero : pricePhase g r D a b X = 0 := by
    funext U
    simp [pricePhase,priceRail,hX]
  rw [hzero,priceFare,if_neg hX]
  exact Vale.rinsed ..

theorem pricePhase_dark (g r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ)
    (Q : Sweep n → Prop) (h δ : ℝ)
    (hw : ∃ v : Scree.Force n → ℝ,
      (∀ X, ForceB a X (pricePhase g r D a b X) h (v X)) ∧ ∀ x : Skye.Seat n,
      (∑ X : Scree.Force n,
        if x ∈ X.val.1.val.2 then a.mass X.val.1.val.2 (v X) else 0) ≤ δ) :
    Dark Q (pricePhase g r D a b) a h δ := by
  refine ⟨hw,fun s _ U _ X V τ _ => ?_⟩
  have hm : (moveForce s X).val.2 = X.val.2.map (boxA s).symm.toEmbedding := rfl
  have hc : charge D a (X.val.2.map (boxA s).symm.toEmbedding) (flashA s V) =
      charge D a X.val.2 V := by
    rw [revoke,price_charge_polar,← charge_oriented,price_sweep_inverse]
  simp only [pricePhase,priceRail_sym,hm,hc,priceScalar_paint]

theorem pricePhase_paid (hg : Continuous g) (hg0 : ∀ t, |g t| ≤ 1)
    (hr : Continuous r) (hD : Decent D a) (ha : 6 ≤ a.B)
    (hM : 0 ≤ M) (hv : ∀ u : SU.group.El, |r (SU.group.chord u ^ 2)| ≤ Real.exp M)
    (h : Loan a l σ κ γ) (hc : 24*M ≤ κ) (hb : l ≤ b)
    (Q : Sweep n → Prop) (q : ℝ) :
    Dark Q (pricePhase g r D a b) a q (Real.exp γ - 1) := by
  apply pricePhase_dark
  exact ⟨priceFare a σ,fun X => pricePhase_press hg hg0 hr hD ha hM hv h hc hb X q,
    fun y => priceFare_sum h.packets y⟩

end
end Paper.Occupied
end

section
/-! A positive-type physical cutoff necessarily has a strictly positive
inverse coupling shift. Only three real coefficients are needed.
The estimate for the normalized Haar autocorrelation does not use a
smooth extension of its trace profile through two. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
namespace Paper.Occupied
open ConnectedCutoff Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

variable {w : SU2 → ℝ} {d : ℝ}

private theorem price_arc_sq (t : ℝ) :
    size (arc 0 t) ^ 2 = 2 - 2 * Real.cos t := by
  rw [core_size]
  simp [arc,Matrix.trace_fin_two,pauli,-Complex.ofReal_cos,-Complex.ofReal_sin,two_mul]
  ring

private theorem price_arc_le (t : ℝ) : size (arc 0 t) ^ 2 ≤ t ^ 2 := by
  rw [price_arc_sq]
  linarith only [Real.one_sub_sq_div_two_le_cos (x:=t)]

private theorem price_cutoff_inv (hw : IsCutoff w) (g : SU2) : w g⁻¹ = w g := by
  obtain ⟨k,_,hk⟩ := hw.smooth
  have h := core_size g⁻¹
  rw [size_inv,core_size] at h
  rw [hk,hk]
  exact congrArg k (by linarith only [h])

section
variable (h1 : 0 < w 1) (hi : ∀ g, w g⁻¹ = w g)
  (hp : ∀ (g : Fin 3 → SU2) (v : Fin 3 → ℝ),
    0 ≤ ∑ i, ∑ j, v i * v j * w ((g i)⁻¹ * g j))

include h1 hi hp

private theorem price_double (g : SU2) :
    1 - w (g * g) / w 1 ≤ 4 * (1 - w g / w 1) := by
  have h := hp ![g⁻¹,1,g] ![1,-2,1]
  have hh : w (g⁻¹ * g⁻¹) = w (g * g) := by rw [← _root_.mul_inv_rev,hi]
  simp [Fin.sum_univ_three,hi,hh] at h
  field_simp
  linarith only [h]

private theorem price_dyadic (t : ℝ) (n : ℕ) :
    1 - w (arc 0 t) / w 1 ≤
      4 ^ n * (1 - w (arc 0 (t / 2 ^ n)) / w 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g := arc 0 (t / 2 ^ (n+1))
    have hg : arc 0 (t / 2 ^ n) = g * g := by
      unfold g
      rw [← arc_add]
      congr 1
      rw [pow_succ]
      field_simp; ring
    refine ih.trans ?_
    rw [hg,pow_succ (4 : ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (price_double h1 hi hp g) (by positivity)

/-- Exact angular bound at any point of vanishing of the cutoff. -/
theorem matchedShift_arc_lower (hd : matchedShift w d) (t : ℝ) (ht : w (arc 0 t) = 0) :
    2 ≤ d * t ^ 2 := by
  obtain ⟨C,δ,hC,hδ,hm⟩ := hd
  have hz : Tendsto (fun n : ℕ => (t / 2 ^ n) ^ 2) atTop (𝓝 0) := by
    have ht' : Tendsto (fun n : ℕ => t / 2 ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
    simpa using ht'.pow 2
  have hn : 0 ≤ max d 0 := le_max_right _ _
  have hlim := ((hz.const_mul C).const_add (max d 0 / 2)).mul_const (t ^ 2)
  rw [mul_zero,add_zero] at hlim
  have hbound : (1 : ℝ) ≤ (max d 0 / 2) * t ^ 2 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [hz.eventually (gt_mem_nhds hδ)] with n hn'
    let x := t / 2 ^ n
    let g := arc 0 x
    have hs : size g ^ 2 ≤ x ^ 2 := price_arc_le x
    obtain ⟨hwg,hl⟩ := hm g (hs.trans_lt hn')
    have hlog := Real.log_le_sub_one_of_pos (div_pos hwg h1)
    rw [Real.log_div hwg.ne' h1.ne'] at hlog
    have hlocal : 1 - w g / w 1 ≤ (max d 0 / 2 + C * x ^ 2) * x ^ 2 := by
      calc
        _ ≤ (d / 2 + C * size g ^ 2) * size g ^ 2 := by
          linarith only [hlog,(abs_le.mp hl).1]
        _ ≤ _ := mul_le_mul
          (add_le_add (div_le_div_of_nonneg_right (le_max_left d 0) (by norm_num))
            (mul_le_mul_of_nonneg_left hs hC)) hs (sq_nonneg _) (by positivity)
    have hx : (4 : ℝ) ^ n * x ^ 2 = t ^ 2 := by
      have he : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by
        rw [← pow_mul,Nat.mul_comm,pow_mul]
        norm_num
      unfold x
      rw [div_pow,he]
      field_simp
    have hdy := price_dyadic h1 hi hp t n
    rw [ht,zero_div,sub_zero] at hdy
    calc
      (1 : ℝ) ≤ 4 ^ n * (1 - w g / w 1) := hdy
      _ ≤ 4 ^ n * ((max d 0 / 2 + C * x ^ 2) * x ^ 2) :=
        mul_le_mul_of_nonneg_left hlocal (by positivity)
      _ = (max d 0 / 2 + C * x ^ 2) * t ^ 2 := by rw [mul_left_comm,hx]
  rcases le_total 0 d with hd0 | hd0
  · rw [max_eq_left hd0] at hbound
    linarith only [hbound]
  · rw [max_eq_right hd0] at hbound
    norm_num at hbound

theorem matchedShift_small_lower (hs : ∀ g, w g ≠ 0 → size g ≤ 1/1000)
    (hd : matchedShift w d) : 2000000 / Real.pi ^ 2 ≤ d := by
  have hπ := Real.pi_pos
  have ht : w (arc 0 (Real.pi / 1000)) = 0 := by
    by_contra h
    have hu := pow_le_pow_left₀
      (show 0 ≤ size (arc 0 (Real.pi / 1000)) from norm_nonneg _) (hs _ h) 2
    rw [price_arc_sq] at hu
    have ha : |Real.pi / 1000| ≤ Real.pi := by
      rw [abs_of_pos (by positivity)]
      linarith only [hπ]
    have hc := Real.cos_le_one_sub_mul_cos_sq ha
    have he : 2 / Real.pi ^ 2 * (Real.pi / 1000) ^ 2 = 2 / (1000 : ℝ) ^ 2 := by
      field_simp
    rw [he] at hc
    linarith only [hc,hu]
  have h := matchedShift_arc_lower h1 hi hp hd _ ht
  rw [div_le_iff₀ (by positivity)]
  linarith only [h]

end

theorem matchedShift_lower (hw : IsCutoff w) (hd : matchedShift w d)
    (hp : ∀ (g : Fin 3 → SU2) (v : Fin 3 → ℝ),
      0 ≤ ∑ i, ∑ j, v i * v j * w ((g i)⁻¹ * g j)) :
    2000000 / Real.pi ^ 2 ≤ d :=
  matchedShift_small_lower hw.one (price_cutoff_inv hw) hp hw.small hd

theorem matchedShift_pos (hw : IsCutoff w) (hd : matchedShift w d)
    (hp : ∀ (g : Fin 3 → SU2) (v : Fin 3 → ℝ),
      0 ≤ ∑ i, ∑ j, v i * v j * w ((g i)⁻¹ * g j)) :
    0 < d :=
  lt_of_lt_of_le (by positivity) (matchedShift_lower hw hd hp)

/-- Any nonpositive shift already fails a finite real positive-type test. -/
theorem matchedShift_obstruction (hw : IsCutoff w) (hd : matchedShift w d) (hz : d ≤ 0) :
    ∃ (g : Fin 3 → SU2) (v : Fin 3 → ℝ),
      (∑ i, ∑ j, v i * v j * w ((g i)⁻¹ * g j)) < 0 := by
  by_contra! hp
  exact (matchedShift_pos hw hd hp).not_ge hz

theorem matchedShift_haarGram_lower {δ : ℝ} (hδ : 0 < δ) (hs : δ ≤ 1/1000)
    (hd : matchedShift (haarGram (unitBump δ)) d) : 2000000 / Real.pi ^ 2 ≤ d := by
  obtain ⟨hb,hsmall,h1⟩ := unitBump_cutoff hδ hs
  refine matchedShift_small_lower (by rw [h1]; exact one_pos) (haarGram_inv _) ?_ ?_ hd
  · intro g v
    apply Complex.zero_le_real.mp
    simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.star_def,Complex.conj_ofReal]
      using haarGram_positive_type hb.continuous g (fun i => (v i : ℂ))
  · intro g hg
    exact (haarGram_small hsmall g hg).trans (by linarith only [hs])

end Paper.Occupied
end
end

section
/-! Transport the fixed smooth Wilson law along the operators of an existing mesh path.
The initial inverse coupling is independent of the path's sharp initial law. -/
set_option autoImplicit false
set_option synthInstance.maxSize 24000
set_option maxRecDepth 7000
set_option maxHeartbeats 1400000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory Filter ConnectedCutoff
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure
open YM.CF.Vale YM.CF.Vale.Grace
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace ComplexOrder
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder

theorem price_sea_vacuum_norm {n : ℕ+} (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (A : GaugeField (n*2)) :
    ‖seaDensity (N:=n) β w (fun _ => 1) A‖ =
      (seaDensity (N:=n) β w (fun _ => 1) A).re := by
  by_cases hz : wilsonWeight β w A = 0
  · simp only [seaDensity,hz,Complex.ofReal_zero,zero_mul,norm_zero,Complex.zero_re]
  have hg := ((step03 (N:=n)).2.2.1 β w hw).1 A hz
  have hn : 0 ≤ wilsonWeight β w A := (wilsonFamily n β hw).nonneg A
  rw [seaDensity,amplitude,map_one,YM.CF.act_one,physical_vacuum _ _ hg,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg hn,massPoly_norm _ _ hg le_rfl,
    massPoly_eval,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ : ℝ} {m N B : Side} {U : Grasp V.U B δ} {W : GivenX V U}
    {J : Robes N V W} {q : Chi} {k i : ℕ}
local notation "a" => (mesh m R.L k)
local notation "M" => (cell m B R.L k)

def priceDown (H : MeshPath J q m k) (β : ℝ) (w : SU2 → ℝ) (i : ℕ)
    (O : GaugeField (Domain a B) → Grassmann M) : OrbitVector (cell m B R.L i) :=
  descend (mesh m R.L) (fun j => meshStep J q H.S H.X j (H.β j) (H.Q j)) i k
    (priceMark a B O (priceRaw U β w))

variable (H : MeshPath J q m k) (β : ℝ) {w : SU2 → ℝ}

theorem priceDown_top (O : GaugeField (Domain a B) → Grassmann M) :
    priceDown H β w k O = priceMark a B O (priceRaw U β w) :=
  descend_self (mesh m R.L) (fun j => meshStep J q H.S H.X j (H.β j) (H.Q j)) _ _

theorem priceDown_step (hi : i < k) (O : GaugeField (Domain a B) → Grassmann M) :
    priceDown H β w i O =
      meshStep J q H.S H.X i (H.β i) (H.Q i) (priceDown H β w (i+1) O) :=
  descend_recurrence (mesh m R.L) (fun j => meshStep J q H.S H.X j (H.β j) (H.Q j)) hi _

variable (hw : IsCutoff w) (hs : ∀ g : SU2, J.k < size g → w g = 0)
include H hw hs

theorem price_initial_reading {O : GaugeField (Domain a B) → Grassmann M} (hO : Tame O) :
    RG.Envelope (priceMark a B O (priceRaw U β w)) ∧
    orbitValue (priceMark a B O (priceRaw U β w)) = latticeIntegral β w O / massIntegral M ∧
    (∀ᵐ X ∂city M, beamZ M (priceMark a B O (priceRaw U β w) X) =
      seaDensity β w O (readLinks X)) := by
  have h : Roof M J.k δ J.n (H.S k) :=
    { H.roof k with paid := fun X => ((H.roof k).paid X).shrink J.hr.le }
  have hsize := J.gran.trans (H.size k)
  have hg (X : Orbit M) (hX : wilsonWeight β w (readLinks X) ≠ 0) : Guard X.1 δ := by
    have hh := h.paid X
    rwa [price_roof_identity h X (readLinks X) (price_read_port X) hs hX] at hh
  have he : (fun X => ((1 : ℝ) : ℂ) • priceRaw (m:=a) U β w X) =ᵐ[integrationLaw M]
      (fun X => (wilsonWeight β w (readLinks X) : ℂ) • changeM (m:=a) U X.1 babyM) := by
    exact Eventually.of_forall fun X => by simp only [Complex.ofReal_one,one_smul,priceRaw]
  refine ⟨priceMark_raw_envelope U β hw hs J.ht (H.room.trans J.hr.le) h hsize hO,?_,?_⟩
  · simpa only [Complex.ofReal_one,one_mul] using (price_mark_integral U hsize hg he hw hO).2
  · have ha := price_mark_ae U hsize hg he O
    simp only [Complex.ofReal_one,one_mul] at ha
    exact ha

theorem priceDown_reading (hi : i ≤ k)
    {O : GaugeField (Domain a B) → Grassmann M} (hO : Tame O) :
    RG.Envelope (priceDown H β w i O) ∧
    orbitValue (priceDown H β w i O) = latticeIntegral β w O / massIntegral M ∧
    orbitNorm (priceDown H β w i O) ≤ orbitNorm (priceMark a B O (priceRaw U β w)) := by
  obtain ⟨he,hv,_⟩ := price_initial_reading H β hw hs hO
  have hr := meshStep_descend J q H.S H.X H.roof H.size H.pose H.β H.Q hi _ he
  have hn := meshStep_descend_norm J q H.S H.X H.roof H.size H.pose H.β H.Q hi _ he
  exact ⟨hr.1,hr.2.trans hv,hn.2⟩

theorem priceDown_expectation (hi : i ≤ k)
    {O : GaugeField (Domain a B) → Grassmann M} (hO : Tame O) :
    orbitValue (priceDown H β w i O) / orbitValue (priceDown H β w i (fun _ => 1)) =
      expectation β w O := by
  rw [(priceDown_reading H β hw hs hi hO).2.1,
    (priceDown_reading H β hw hs hi (tame_const 1)).2.1,div_div_div_cancel_right₀ mass_ne]
  rfl

/-- The vacuum saturates the contracted variation inequality at every retained level. -/
theorem priceDown_vacuum_norm (hi : i ≤ k) :
    orbitNorm (priceDown H β w i (fun _ => 1)) =
      (orbitValue (priceDown H β w i (fun _ => 1))).re := by
  have hO : Tame (fun _ : GaugeField (Domain a B) => (1 : Grassmann M)) := tame_const 1
  obtain ⟨he,hv,ha⟩ := price_initial_reading H β hw hs hO
  have h0 : orbitNorm (priceMark a B (fun _ => 1) (priceRaw U β w)) =
      (orbitValue (priceMark a B (fun _ => 1) (priceRaw U β w))).re := by
    unfold orbitNorm orbitValue
    refine Eq.trans ?_ (integral_re (orbit_integrable he))
    apply integral_congr_ae
    filter_upwards [ha] with X hX
    rw [hX]
    exact price_sea_vacuum_norm (n:=M) β hw (readLinks X)
  obtain ⟨_,hr,hn⟩ := priceDown_reading H β hw hs hi hO
  refine le_antisymm (hn.trans_eq ?_) ((Complex.re_le_norm _).trans (orbitNorm_value _))
  rw [h0,hv,hr]

theorem priceDown_probability (hi : i ≤ k) :
    Integrable (priceDown H β w i (fun _ => 1)) (city (cell m B R.L i)) ∧
    (∀ᵐ X ∂city (cell m B R.L i),
      0 ≤ beamZ _ (priceDown H β w i (fun _ => 1) X)) ∧
    orbitValue (priceDown H β w i (fun _ => 1)) ≠ 0 := by
  obtain ⟨he,hr,_⟩ := priceDown_reading H β hw hs hi (tame_const 1)
  refine ⟨?_,orbit_nonnegative he (priceDown_vacuum_norm H β hw hs hi).le,?_⟩
  · obtain ⟨C,hC⟩ := he.cost
    exact Integrable.of_bound he.meas.aestronglyMeasurable C (ae_of_all _ hC)
  · rw [hr]
    exact ne_of_gt (((step03 (N:=M)).2.2.1 β w hw).2.1)


open scoped Topology

omit H in
/-- A common subsequence for both laws and all retained gauge tests.
The two limit families may differ. -/
theorem price_joint_limit (period : ℕ → Side) (depth : ℕ → ℕ)
    (hd : Tendsto depth atTop atTop)
    (G : ∀ p n, MeshPath J q (period p) (depth n)) (b : ℕ → ℕ → ℝ) :
    ∃ (μ ν : ∀ p i, ProbabilityMeasure (GaugeField (cell (period p) B R.L i*2))) (φ : ℕ → ℕ),
      StrictMono φ ∧ ∀ p i (f : BoundedContinuousFunction (GaugeField (cell (period p) B R.L i*2)) ℂ),
        Tendsto (fun n => gaugeReading ((G p (φ n)).v i) f) atTop
          (𝓝 (∫ U, f U ∂(μ p i : Measure (GaugeField (cell (period p) B R.L i*2))))) ∧
        Tendsto (fun n => gaugeReading
          (priceDown (G p (φ n)) (b p (φ n)) w i (fun _ => 1)) f) atTop
          (𝓝 (∫ U, f U ∂(ν p i : Measure (GaugeField (cell (period p) B R.L i*2))))) := by
  obtain ⟨μ,φ,hφ,hμ⟩ := mesh_common_subsequence period depth hd G
  obtain ⟨ν,ψ,hψ,hν⟩ := orbit_gauge_subsequence
    (fun j : ℕ × ℕ => cell (period j.1) B R.L j.2)
    (fun j n => priceDown (G j.1 (φ n)) (b j.1 (φ n)) w j.2 (fun _ => 1)) (fun j =>
      ((hd.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop j.2)).mono
        fun n hn => priceDown_probability (G j.1 (φ n)) (b j.1 (φ n)) hw hs hn)
  exact ⟨μ,fun p i => ν (p,i),φ ∘ ψ,hφ.comp hψ,fun p i f =>
    ⟨(hμ p i f).comp hψ.tendsto_atTop,hν (p,i) f⟩⟩

end
end Paper.Occupied
end
