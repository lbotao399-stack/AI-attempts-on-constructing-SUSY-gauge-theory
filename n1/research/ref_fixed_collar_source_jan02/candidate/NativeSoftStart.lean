import YM.CF.Vp929.Retag.Arrival
import YM.CF.Taxi.Visa

/-! Fixed-radius smooth scalar startup for the actual `Branch.start` receiver.
This is a work-in-progress source until replay against the complete native dependency chain. -/
noncomputable section
namespace YM.CF.SplitFlag.SoftStart
open Function Filter Finset MeasureTheory
open YM RG Lattice Wilson CF Skye Scree Taxi WilsonStartup
open YM.CF.Py.Rate
open scoped Topology BigOperators Classical

variable {n : Side} (b : BudgetPoint) (c : Clip)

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

/-- The old anchor-summed `TagRoom` explicitly prices the widened support.
This theorem uses exactly that price, not the narrower scalar-startup count. -/
lemma forceEntry_budget (collar : SU.E → ℝ) (hc : ∀ u, 0 ≤ collar u ∧ collar u ≤ 1)
    (hg : ∀ g u, collar (g*u*g⁻¹) = collar u) (hm : Measurable collar)
    (hd : Decent c b) (hr : 12 ≤ b.B) (z : ℂ) (hz : 0 ≤ z.re) (σ γ w : ℝ)
    (hs : σ ≤ z.re * gain b) (A : ℂ →L[ℝ] ℝ) (ha : ∀ z, |A z| ≤ ‖z‖)
    (hroom : TagRoom b (σ:=σ) (γ:=γ))
    (hturn : ∀ (s : Sweep n) M, JetS s.s s.charge (detX s.s) M → ∀ (i : Force n) (V : Pane n) (τ : Ids n),
      forceEntry b c collar z A (moveForce s i) (flashA s V,bun s τ) =
      paintR s.charge (detX s.s) (prepU (castX s) M (xtra s.charge) n) (forceEntry b c collar z A i (V,τ))) :
    Dark Utrue (forceEntry b c collar z A) b w (Real.exp γ - 1) := by
  refine ⟨⟨fun i => quote b i σ, ?_, fun x => TagRoom.earns b hroom x⟩, ?_⟩
  · exact fun i => forceEntry_shape b c collar hc hg hm hd hr z hz σ w hs A ha i
  · intro s _ M hM i V τ _
    exact hturn s M hM i V τ

end YM.CF.SplitFlag.SoftStart
