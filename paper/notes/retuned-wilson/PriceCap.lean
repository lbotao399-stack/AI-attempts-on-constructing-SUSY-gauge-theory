import PriceCharge
import PriceExtension
import YM.CF.Vp929.Stage.Branch

/-! # Fixed Wilson initial data on the native branch strip -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 24000
set_option maxRecDepth 7000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.RG
open YM.CF.Cube YM.CF.Skye YM.CF.Scree YM.CF.Tulip YM.CF.Ione
open YM.CF.Py YM.CF.Py.Rate YM.CF.Vale YM.CF.Vale.Grace
open YM.CF.Thera YM.CF.Paige YM.CF.Spire YM.CF.Peaks YM.CF.Dial YM.Tree
open Cascade
open YM.WilsonStartup YM.WilsonStartup.Start
open YM.Push.SectorMeasure (Chi)
open Filter MeasureTheory ConnectedCutoff
open scoped Matrix.Norms.L2Operator ContDiff
attribute [local instance] opCStarAlgebra
noncomputable section

section Pair
variable {n : Side}

def priceForcePair (D : Clip) (a : BudgetPoint) (r : ℝ → ℝ) (z : ℂ) :
    Pair (ForceBudget n) :=
  (pricePhase (fun t => Real.cos (-z.im * t)) r D a z.re,
   pricePhase (fun t => Real.sin (-z.im * t)) r D a z.re)

def priceStart (D : Clip) (a : BudgetPoint) (f r : ℝ → ℝ) (z : ℂ) :
    Pair (Corr n) :=
  priceCorrPair D f z (priceForcePair D a r z)

theorem priceForcePair_real (D : Clip) (a : BudgetPoint) (r : ℝ → ℝ) (b : ℝ) :
    priceForcePair (n:=n) D a r (b : ℂ) = (priceFuel r D a b,0) := by
  apply Prod.ext
  · funext X V
    simp [priceForcePair,pricePhase,priceFuel]
  · funext X V
    simp [priceForcePair,pricePhase]

theorem priceStart_real (D : Clip) (a : BudgetPoint) (f r : ℝ → ℝ) (b : ℝ) :
    priceStart (n:=n) D a f r (b : ℂ) =
      ((priceInk f (b*(1-D.direct)),priceFuel r D a b),0) := by
  rw [priceStart,priceForcePair_real,priceCorrPair_real]

theorem priceStart_im_zero (D : Clip) (a : BudgetPoint) (f r : ℝ → ℝ)
    {z : ℂ} (hz : z.im = 0) : (priceStart (n:=n) D a f r z).2 = 0 := by
  have he : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
  rw [he,priceStart_real]

private theorem price_force_pair_paid {D : Clip} {a : BudgetPoint} {r : ℝ → ℝ}
    {M l σ κ γ v : ℝ} (hr : Continuous r) (hD : Decent D a) (ha : 6 ≤ a.B)
    (hM : 0 ≤ M) (hv : ∀ g : SU.group.El, |r (SU.group.chord g ^ 2)| ≤ Real.exp M)
    (hl : Loan a l σ κ γ) (hc : 24*M ≤ κ) (hγ : Real.exp γ - 1 ≤ v)
    {z : ℂ} (hb : l ≤ z.re) (h : ℝ) :
    Both (fun X => Dark Utrue X a h v) (priceForcePair (n:=n) D a r z) := by
  have pay (g : ℝ → ℝ) (hg : Continuous g) (hg₀ : ∀ t, |g t| ≤ 1) :
      Dark Utrue (pricePhase (n:=n) g r D a z.re) a h v := by
    obtain ⟨⟨w,hw,hs⟩,he⟩ :=
      pricePhase_paid (n:=n) hg hg₀ hr hD ha hM hv hl hc hb Utrue h
    exact ⟨⟨w,hw,fun i => (hs i).trans hγ⟩,he⟩
  exact ⟨pay (fun t => Real.cos (-z.im*t)) (by fun_prop) (fun _ => Real.abs_cos_le_one _),
         pay (fun t => Real.sin (-z.im*t)) (by fun_prop) (fun _ => Real.abs_sin_le_one _)⟩

end Pair

variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ ρ x h delay : ℝ} {B m N : Side} {U : Grasp V.U B δ}
    {W : GivenX V U} {N₀ k : ℕ} {J : Robes N V W} {q : Chi} {D : ℝ → ℝ}

def priceBranch (A : Py.Rate.Branch W m k x N₀) (f r : ℝ → ℝ) :
    Py.Rate.Branch W m k x N₀ :=
  { A with start := priceStart K.top.clip (A.T.a k) f r }

theorem priceBranch_real (A : Py.Rate.Branch W m k x N₀) (f r : ℝ → ℝ) (b : ℝ) :
    let Z := priceLaunch V.L b (A.T.a k) f r (cell m B R.L k)
    (priceBranch A f r).start (b : ℂ) = ((Z.F,Z.K),0) :=
  priceStart_real K.top.clip (A.T.a k) f r b

theorem price_depth_grows (R : RG.Patch) (hx : 0 < x) :
    Tendsto (hat R.L x) atTop atTop := by
  have hp : 0 < billX R.L := mul_pos (Gauge.slopeConstant_pos yet_one)
    (Real.log_pos (by exact_mod_cast (show 1 < R.L.val from
      lt_of_lt_of_le (by decide) R.coarse)))
  have hle : ∀ᶠ j : ℕ in atTop, billX R.L * j ≤ hat R.L x j :=
    Eventually.of_forall fun j => by rw [mul_comm]; exact le_add_of_nonneg_left hx.le
  exact tendsto_atTop_mono' atTop hle (tendsto_natCast_atTop_atTop.const_mul_atTop hp)

private theorem price_profile_bounded {r : ℝ → ℝ} (hr : Continuous r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g : SU.group.El, |r (SU.group.chord g ^ 2)| ≤ Real.exp M := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hr.comp (SU.group.continuous_chord.pow 2)).continuousOn
  refine ⟨|C|,abs_nonneg _,fun g => ?_⟩
  have hb : |r (SU.group.chord g ^ 2)| ≤ C :=
    (Real.norm_eq_abs _).symm.trans_le (hC g (Set.mem_univ g))
  exact hb.trans ((le_abs_self _).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

/-- The change of cutoff preserves the month, the forest averages, and all
the data in the recursion except its pair of initial activities. The
physical inverse Wilson coupling on the real axis is b - d. -/
theorem price_cap (W : GivenX V U) {w : SU2 → ℝ} (hw : IsCutoff w)
    (hx : 0 < x) (hD : K.top.clip.direct ≤ 1) :
    ∃ (d : ℝ) (f r : ℝ → ℝ), matchedShift w d ∧ ContDiff ℝ ∞ f ∧ f 0 = 0 ∧
      _root_.deriv f 0 = 0 ∧ Continuous r ∧
      (∀ g : SU2, r (size g ^ 2) = Real.exp (d/2 * size g ^ 2) * w g / w 1) ∧
    ∀ᶠ i : ℕ in atTop, ∀ (N₀ : ℕ) (m : Side) (A : Py.Rate.Branch W m (i+1) x N₀)
      (h : ℝ), 0 ≤ h → ∀ (D : ℝ → ℝ), Prices R.L D (hat R.L x (i+1)) →
      (∀ z : ℂ, enters (hat R.L x (i+1)) z →
        (priceBranch A f r).allCorr h (i+1) ((priceBranch A f r).start z) ∧
        (z.im = 0 → ((priceBranch A f r).start z).2 = 0)) ∧
      Decent K.top.clip (A.T.a (i+1)) ∧
      (∀ g : SU2, size g ≤ (A.T.a (i+1)).threshold → 0 < w g ∧ f (size g ^ 2) =
        Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2) := by
  obtain ⟨d,f,r,hd,hf,hf0,hf1,hr,hrw,hε⟩ := price_all_small W hw hx hD
  obtain ⟨M,hM,hv⟩ := price_profile_bounded hr
  have he : 0 < (1/4000 : ℝ) := by norm_num
  have ht := price_depth_grows R hx
  refine ⟨d,f,r,hd,hf,hf0,hf1,hr,hrw,?_⟩
  filter_upwards [hε _ he,price_covered W hx,price_loan_month W hx hD M he,
      ht.eventually_ge_atTop (Real.exp 1),ht.eventually_ge_atTop (billX R.L)]
    with i hI ha hL hi ht'
  intro N₀ m A h' hh D hp
  obtain ⟨hdec,σ,κ,γ,hl,hc,_,_,hγ⟩ := hL N₀ A.T
  have hy := hx.trans_le (crown R.L x (i+1))
  refine ⟨?_,hdec,(hI N₀ A.T (hat R.L x (i+1)) ⟨by linarith,by linarith⟩).2.1⟩
  intro z hz
  refine ⟨?_,fun him => priceStart_im_zero K.top.clip (A.T.a (i+1)) f r him⟩
  let a := A.T.a (i+1)
  let u := (1/4000:ℝ) * meshSmallness R.L x i
  let v := meshSmallness R.L x (i+1) / 1000
  have hu : 0 ≤ u := mul_nonneg (by norm_num)
    ((one_div_pos.mpr hy).le.trans (meshSmallness_lower R.L hx i))
  have huv : 2*u ≤ v := by
    unfold u v
    linarith only [price_mesh_ratio R.L hx i hi ht']
  have hb := (price_matched_pair (z:=z) hp.peri hz).1.1
  have hforced : Both (fun X => Dark Utrue X a h' v)
      (priceForcePair (n:=cell m B R.L (i+1)) K.top.clip a r z) :=
    price_force_pair_paid hr hdec (ha N₀ A.T) hM hv hl hc
      (hγ.trans ((show u ≤ 2*u by linarith).trans huv)) hb h'
  refine price_step_charged K.top.clip f (priceFuel r K.top.clip a)
    (a:=a) (I:=A.last.Q (i+1)) (j:=K.j) (L:=R.L.val) (h:=h')
    (y:=hat R.L x (i+1)) (z:=z) ?_ hu hh hp.peri hz huv hforced
  intro b hb
  obtain ⟨hinc,hdark,hstd,hvac⟩ := (hI N₀ A.T b hb).2.2 (cell m B R.L (i+1)) h' Utrue
  exact price_charged hinc hdark (hstd K.j _) hvac

end
end Paper.Occupied
