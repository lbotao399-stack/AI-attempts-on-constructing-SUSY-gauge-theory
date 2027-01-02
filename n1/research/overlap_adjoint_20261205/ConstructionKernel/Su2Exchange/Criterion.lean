import Su2Exchange.Cancellation

/-! Prescribed-set exponential energy moments transfer from one field to the full oriented pair. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {Y : Type} [MeasurableSpace Y]

variable [Fintype E] {γ : Measure Y} [SigmaFinite γ]
    {b : E → (I → Y) → ℝ}
    {f g : (I → Y) → ℂ}

variable {u : Y → ℝ} {t D R : ℝ}

def energy (u : Y → ℝ) (K : Finset I) (w : I → Y) :=
  ∑ i ∈ K, (u (w i))^2

def pairEnergy (u : Y → ℝ) (K : Finset I) (z : Pair I Y) :=
  energy u K z.1 + energy u K z.2

def thermal (u : Y → ℝ) (t : ℝ) (b : E → (I → Y) → ℝ)
    (K : Finset I) (w : I → Y) :=
  Real.exp (t * energy u K w) * full b w

def thermalPair (u : Y → ℝ) (t : ℝ) (b : E → (I → Y) → ℝ)
    (K : Finset I) (z : Pair I Y) :=
  Real.exp (t * pairEnergy u K z) * total (factors b z)

def ExponentialMoment (γ : Measure Y) (b : E → (I → Y) → ℝ)
    (u : Y → ℝ) (t D : ℝ) : Prop :=
  ∀ K, Integrable (thermal u t b K) (reference I γ) ∧
    (∫ w, thermal u t b K w ∂reference I γ) ≤
      D^K.card * ∫ w, full b w ∂reference I γ

theorem fixed_energy (u : Y → ℝ) (K : Finset I) (z : Pair I Y) (a : Mask I) :
    pairEnergy u K (orient Y a z) = pairEnergy u K z := by
  rw [orient_value]
  unfold pairEnergy energy
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases h : a i <;> simp [select,toggle,h,add_comm]

theorem thermal_identity (u : Y → ℝ) (t : ℝ) (b : E → (I → Y) → ℝ)
    (K : Finset I) (z : Pair I Y) :
    thermalPair u t b K z =
    ∑ a, thermal u t b K (orient Y a z).1 * thermal u t b K (orient Y a z).2 := by
  rw [thermalPair,total,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← fixed_energy u K z a,full_mass]
  unfold pairEnergy donor thermal
  rw [mul_add,Real.exp_add]
  ring

theorem doubled_moment (hp : ∀ e w, 0 ≤ b e w) (hm : ExponentialMoment γ b u t D)
    (K : Finset I) :
    Integrable (thermalPair u t b K) (two I γ) ∧
    (∫ z, thermalPair u t b K z ∂two I γ) ≤ scaledMass γ b * (D^2)^K.card := by
  obtain ⟨hi,hi'⟩ := hm K
  have hh := average_orientations (γ:=γ) (I:=I)
    (u:=fun z => thermal u t b K z.1 * thermal u t b K z.2) (hi.mul_prod hi)
  have he : thermalPair u t b K = fun z =>
      ∑ a, thermal u t b K (orient Y a z).1 * thermal u t b K (orient Y a z).2 :=
    funext (thermal_identity _ _ _ _)
  rw [he]
  refine ⟨hh.1,?_⟩
  rw [hh.2,nsmul_eq_mul,two,integral_prod_mul,← sq]
  have hn : 0 ≤ ∫ w, thermal u t b K w ∂reference I γ :=
    integral_nonneg fun w => mul_nonneg (Real.exp_pos _).le (prod_nonneg fun e _ => hp e w)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hi' 2) (Nat.cast_nonneg _)).trans
  rw [mul_pow,← pow_mul,mul_comm K.card, pow_mul,scaledMass]
  exact le_of_eq (by ring)

end XuGap.Su2Construction.Exchange
end

/-! A simultaneous bad-site estimate with no conditioning on the exterior. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {Y : Type} [MeasurableSpace Y]

variable [Fintype E] {γ : Measure Y} [SigmaFinite γ]
    {b : E → (I → Y) → ℝ}
    {f g : (I → Y) → ℂ}

variable {u : Y → ℝ} {t D R : ℝ}

/-- Bad on the pair if the sum of its two squared sizes exceeds R².
On its complement each of the two individual sizes is at most R in modulus. -/
def badSites (u : Y → ℝ) (R : ℝ) (z : Pair I Y) :=
  univ.filter fun i => R^2 < (u (z.1 i))^2 + (u (z.2 i))^2

omit [DecidableEq I] in
theorem bad_event (hu : Measurable u) (R : ℝ) (i : I) :
    MeasurableSet {z : Pair I Y | i ∈ badSites u R z} := by
  simp only [badSites,mem_filter,mem_univ,true_and]
  exact measurableSet_lt measurable_const
    (((hu.comp ((measurable_pi_apply i).comp measurable_fst)).pow_const 2).add
      ((hu.comp ((measurable_pi_apply i).comp measurable_snd)).pow_const 2))

omit [MeasurableSpace Y] [DecidableEq I] in
theorem good_select {z : Pair I Y} {i : I} (hR : 0 ≤ R) (hi : i ∉ badSites u R z)
    (a : Mask I) : |u (select z a i)| ≤ R := by
  simp only [badSites,mem_filter,mem_univ,true_and,not_lt] at hi
  cases h : a i <;> simp [select,h] <;>
    apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg (u (z.1 i)),sq_nonneg (u (z.2 i))]

omit [MeasurableSpace Y] [DecidableEq I] in
theorem forced_energy {K : Finset I} {z : Pair I Y} (h : K ⊆ badSites u R z) :
    K.card * R^2 ≤ pairEnergy u K z := by
  unfold pairEnergy energy
  rw [← sum_add_distrib,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  exact (mem_filter.mp (h hi)).2.le

theorem thermal_tail (hp : ∀ e w, 0 ≤ b e w) (hm : ExponentialMoment γ b u t D)
    (ht : 0 ≤ t) (K : Finset I) (R : ℝ) :
    (∫ z, if K ⊆ badSites u R z then total (factors b z) else 0 ∂two I γ) ≤
      scaledMass γ b * ∏ _i ∈ K, (D^2 * Real.exp (-t * R^2)) := by
  obtain ⟨hi,hb⟩ := doubled_moment hp hm K
  have hn (z : Pair I Y) : 0 ≤ total (factors b z) :=
    total_pos (fun e _ => hp e _)
  let c := Real.exp (-t * R^2)
  have hcn : 0 ≤ c^K.card := pow_nonneg (Real.exp_pos _).le _
  apply le_trans _ ((mul_le_mul_of_nonneg_left hb hcn).trans_eq (by rw [prod_const,mul_pow]; dsimp [c]; ring))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi.const_mul _) ?_
  · apply Eventually.of_forall
    intro z
    simp only [Pi.zero_apply]
    split
    · exact hn z
    exact le_rfl
  apply Eventually.of_forall
  intro z
  dsimp only [thermalPair]
  rw [← mul_assoc]
  split
  next h =>
    apply le_mul_of_one_le_left (hn _)
    dsimp [c]
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.one_le_exp_iff]
    nlinarith [mul_le_mul_of_nonneg_left (forced_energy h) ht]
  exact mul_nonneg (mul_nonneg hcn (Real.exp_pos _).le) (hn _)

end XuGap.Su2Construction.Exchange
end

/-! Fourth moment of the sitewise replica difference from the original one-replica exponential moment. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {Y : Type} [MeasurableSpace Y]

variable [Fintype E] {γ : Measure Y} [SigmaFinite γ]
    {b : E → (I → Y) → ℝ}
    {f g : (I → Y) → ℂ}

variable {u : Y → ℝ} {t D R : ℝ}

def variation (u : Y → ℝ) (z : Pair I Y) (i : I) :=
  u (z.1 i) + u (z.2 i)

theorem fourth_exp (ht : 0 < t) (x y : ℝ) :
    (x+y)^4 ≤ 16 / t^2 * Real.exp (t * (x^2+y^2)) := by
  have hb : 0 ≤ t * (x+y)^2 := by positivity
  have h1 : t * (x+y)^2 ≤ 4 * Real.exp (t * (x^2+y^2)/2) := by
    have hs := mul_nonneg ht.le (sq_nonneg (x-y))
    linarith [Real.add_one_le_exp (t * (x^2+y^2)/2)]
  have h2 := pow_le_pow_left₀ hb h1 2
  rw [mul_pow,mul_pow,← Real.exp_nat_mul,show (↑(2:ℕ):ℝ) * (t * (x^2+y^2)/2) = t * (x^2+y^2)
    by norm_num; ring] at h2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < t^2)).mpr
  convert h2 using 1 <;> ring

theorem variation_moments (hu : Measurable u) (hb : ∀ e, Measurable (b e))
    (hp : ∀ e w, 0 ≤ b e w) (hm : ExponentialMoment γ b u t D) (ht : 0 < t) :
    Moments (two I γ) (factors b) (variation u) (scaledMass γ b) (16 / t^2 * D^2) := by
  intro i
  have hme : Measurable (fun z : Pair I Y => variation u z i) :=
    (hu.comp ((measurable_pi_apply i).comp measurable_fst)).add
      (hu.comp ((measurable_pi_apply i).comp measurable_snd))
  have htme : Measurable (fun z => total (factors b z)) := by
    unfold total
    apply Finset.measurable_sum
    intro a _
    simp_rw [full_mass]
    have hfull : Measurable (full b) := Finset.measurable_prod _ (fun e _ => hb e)
    exact ((hfull.comp measurable_fst).mul (hfull.comp measurable_snd)).comp (orient Y a).measurable
  have hpt (z : Pair I Y) : 0 ≤ total (factors b z) := total_pos (fun e _ => hp e _)
  have hle (z : Pair I Y) : (variation u z i)^4 * total (factors b z) ≤
      16 / t^2 * thermalPair u t b {i} z := by
    rw [thermalPair,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hpt z)
    simp only [pairEnergy,energy,sum_singleton,variation]
    exact fourth_exp ht _ _
  obtain ⟨hi,hi'⟩ := doubled_moment hp hm {i}
  have him := hi.const_mul (16 / t^2)
  have hv : Integrable (fun z => (variation u z i)^4 * total (factors b z)) (two I γ) := by
    apply him.mono' ((hme.pow_const 4).mul htme).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (hpt z))]
    exact hle z
  refine ⟨hv,(integral_mono hv him hle).trans ?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ 16 / t^2)).trans
  rw [card_singleton,pow_one]
  exact le_of_eq (by ring)

end XuGap.Su2Construction.Exchange
end

/-! Small short factors, arbitrary hard defects, and globally bounded long factors. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {Y : Type} [MeasurableSpace Y]

variable [Fintype E] {γ : Measure Y} [SigmaFinite γ]
    {b : E → (I → Y) → ℝ}
    {f g : (I → Y) → ℂ}

variable {u : Y → ℝ} {t D R : ℝ}

variable [DecidableEq E] {X : E → Finset I} {B : I → Finset I}
    {H : Finset E} {v : E → ℝ}

/-- H consists of labels controlled everywhere, including on incompatible
hybrid configurations. The other factors can have hard zeros. -/
def safe (X : E → Finset I) (H : Finset E) (T : Finset I) :=
  univ.filter fun e => e ∈ H ∨ ∀ i ∈ X e, i ∉ T

def BallCover (X : E → Finset I) (B : I → Finset I) (H : Finset E) : Prop :=
  ∀ e ∉ H, ∀ i ∈ X e, X e ⊆ B i

def Controlled (b : E → (I → Y) → ℝ) (u : Y → ℝ) (R : ℝ)
    (X : E → Finset I) (H : Finset E) (v : E → ℝ) : Prop :=
  ∀ e w, (e ∈ H ∨ ∀ i ∈ X e, |u (w i)| ≤ R) →
    Real.exp (-(v e)) ≤ b e w ∧ b e w ≤ Real.exp (v e)

def Supported (X : E → Finset I) (b : E → (I → Y) → ℝ) : Prop :=
  ∀ e w w', (∀ i ∈ X e, w i = w' i) → b e w = b e w'

omit [Fintype I] [DecidableEq I] [MeasurableSpace Y] [Fintype E] [DecidableEq E] in
theorem from_sites (h : Supported X b) (z : Pair I Y) : Depends X (factors b z) := by
  intro e a c he
  apply h
  intro i hi
  simp [select,he i hi]

theorem safe_event (hu : Measurable u) (X : E → Finset I) (H : Finset E) (R : ℝ) (e : E) :
    MeasurableSet {z : Pair I Y | e ∈ safe X H (badSites u R z)} := by
  simp only [safe,mem_filter,mem_univ,true_and]
  by_cases he : e ∈ H
  · simp [he]
  rw [show {z : Pair I Y | e ∈ H ∨ ∀ i ∈ X e, i ∉ badSites u R z} =
    ⋂ i ∈ X e, {z : Pair I Y | i ∈ badSites u R z}ᶜ by ext z; simp [he]]
  exact MeasurableSet.biInter (X e).countable_toSet fun i _ => (bad_event hu R i).compl

theorem cover_short (h : BallCover X B H) (T : Finset I) :
    Covers X B (safe X H T) T := by
  intro e he
  simp only [safe,mem_filter,mem_univ,true_and] at he
  push_neg at he
  obtain ⟨he',i,hi,hi'⟩ := he
  exact ⟨i,hi',h e he' i hi⟩

omit [MeasurableSpace Y] in
theorem controlled_open (h : Controlled b u R X H v) (hr : 0 ≤ R) (z : Pair I Y)
    (e : E) (he : e ∈ safe X H (badSites u R z)) (a : Mask I) :
    opened (factors b z) e a ≤ 4 * v e * doubled (factors b z) e a := by
  apply opened_bound
  intro c
  apply h
  exact ((mem_filter.mp he).2).imp_right fun h' i hi => good_select hr (h' i hi) c

end XuGap.Su2Construction.Exchange
end

/-! From local factors and a one-replica moment to the normalized complex bilinear estimate. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {Y : Type} [MeasurableSpace Y]

variable [Fintype E] {γ : Measure Y} [SigmaFinite γ]
    {b : E → (I → Y) → ℝ}
    {f g : (I → Y) → ℂ}

variable {u : Y → ℝ} {t D R : ℝ}

variable [DecidableEq E] {X : E → Finset I} {B : I → Finset I}
    {H : Finset E} {v : E → ℝ}

variable {ρ : I → I → ℝ} {s : ℝ} {d c : I → ℝ}

def activity (D t R : ℝ) (v : E → ℝ) : E ⊕ I → ℝ :=
  Sum.elim (fun e => 4*v e) (fun _ => D^2 * Real.exp (-t*R^2))

theorem comparison (hu : Measurable u) (hb : ∀ e, Measurable (b e))
    (hp : ∀ e w, 0 ≤ b e w) (hm : ExponentialMoment γ b u t D) (ht : 0 < t)
    (hr : 0 ≤ R) (hv : ∀ e, 0 ≤ v e)
    (hs : Supported X b) (hB : BallCover X B H) (h : Controlled b u R X H v) :
    Comparison (two I γ) (factors b) (fun z => safe X H (badSites u R z))
      (badSites u R) X B (scaledMass γ b) (fun e => 4*v e)
      (fun _ => D^2 * Real.exp (-t*R^2)) where
  positive := fun _ e _ => hp e _
  measurable := by
    intro e a
    apply (hb e).comp
    apply measurable_pi_lambda
    intro i
    by_cases hi : a i = true
    · simp only [select,hi,if_true]
      exact (measurable_pi_apply i).comp measurable_snd
    simp only [select,hi,if_false]
    exact (measurable_pi_apply i).comp measurable_fst
  integrable := by
    have hi : Integrable (full b) (reference I γ) := by
      have he : thermal u t b ∅ = full b := by funext w; simp [thermal,energy]
      rw [← he]
      exact (hm ∅).1
    exact (total_integral hi).1
  controlled := safe_event hu X H R
  bad := bad_event hu R
  depends := from_sites hs
  covers := fun _ => cover_short hB _
  size := controlled_open h hr
  nonnegative := ⟨by unfold scaledMass; positivity,fun e => mul_nonneg (by norm_num) (hv e),
    fun _ => by positivity⟩
  tail := fun K => thermal_tail hp hm ht.le K R

/-- The exact replica criterion for a product of site references times
nonnegative factors. Supplied energies and site estimates concern only the
original one-replica law and the explicit functions on the product. -/
theorem criterion (hu : Measurable u) (hb : ∀ e, Measurable (b e))
    (hp : ∀ e w, 0 ≤ b e w) (hm : ExponentialMoment γ b u t D) (ht : 0 < t)
    (hr : 0 ≤ R) (hv : ∀ e, 0 ≤ v e)
    (hs : Supported X b) (hB : BallCover X B H) (h : Controlled b u R X H v)
    (hz : 0 < ∫ w, full b w ∂reference I γ)
    (hint : Integrable (numerator b f g) (two I γ))
    (hs' : 0 ≤ s) (hρ : ∀ i, ρ i i = 0) (htri : ∀ i j k, ρ i k ≤ ρ i j + ρ j k)
    (hrow : ∀ i, Row (Sum.elim X B) (activity D t R v) ρ (2*s) i ≤ 1)
    (hd : ∀ i, 0 ≤ d i) (hc : ∀ i, 0 ≤ c i)
    (hf : ∀ z i a, ‖observe f z a - observe f z (toggle {i} a)‖ ≤ d i * variation u z i)
    (hg : ∀ z i a, ‖observe g z a - observe g z (toggle {i} a)‖ ≤ c i * variation u z i) :
    ‖(∫ z, numerator b f g z ∂two I γ) / (Complex.ofReal (∫ w, full b w ∂reference I γ))^2‖ ≤
      (2*(16 / t^2 * D^2)+1) * ∑ i, ∑ j, d i * c j * Real.exp (-s * ρ i j) :=
  normalized (comparison hu hb hp hm ht hr hv hs hB h)
    (variation_moments hu hb hp hm ht) hz hint hs' hρ htri hrow hd hc
    (fun z => site_oscillation (hf z)) (fun z => site_oscillation (hg z))

end XuGap.Su2Construction.Exchange
end
