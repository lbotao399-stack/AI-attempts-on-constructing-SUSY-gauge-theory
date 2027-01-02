import Su2Exchange.Peierls

/-! Fractional powers of local energy moments by convexity after subtracting the per-site normalization. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {v : I → ℝ} {L : ℝ}
def coin (v : I → ℝ) (K : Finset I) :=
  (∏ i ∈ K, v i) * ∏ i ∈ univ \ K, (1-v i)

omit [Fintype I] [DecidableEq I] in
theorem bernoulli {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (x : ℝ) :
    Real.exp (z*x) ≤ z * Real.exp x + (1-z) := by
  have h := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ (0:ℝ)) hz
    (sub_nonneg.mpr hz') (show z+(1-z)=1 by ring)
  simpa using h

theorem coin_nonneg (h : ∀ i, 0 ≤ v i) (h' : ∀ i, v i ≤ 1) (K : Finset I) :
    0 ≤ coin v K :=
  mul_nonneg (prod_nonneg fun i _ => h i) (prod_nonneg fun i _ => sub_nonneg.mpr (h' i))

theorem coin_sum (v : I → ℝ) : ∑ K ∈ univ.powerset, coin v K = 1 := by
  unfold coin
  rw [← prod_add v (fun i => 1-v i)]
  simp

theorem weighted_exponential (h : ∀ i, 0 ≤ v i) (h' : ∀ i, v i ≤ 1) (x : I → ℝ) :
    Real.exp (∑ i, v i*x i) ≤
      ∑ K ∈ univ.powerset, coin v K * Real.exp (∑ i ∈ K, x i) := by
  rw [Real.exp_sum]
  apply (prod_le_prod (fun i _ => (Real.exp_pos _).le) (fun i _ => bernoulli (h i) (h' i) (x i))).trans
  rw [prod_add (fun i => v i * Real.exp (x i)) (fun i => 1-v i)]
  apply le_of_eq
  refine sum_congr rfl fun K _ => ?_
  rw [prod_mul_distrib,coin,Real.exp_sum,mul_right_comm]

theorem shifted_exponential (h : ∀ i, 0 ≤ v i) (h' : ∀ i, v i ≤ 1)
    (hL : 1 ≤ L) {k : ℕ} (hs : ∑ i, v i ≤ k) (x : I → ℝ) :
    Real.exp (∑ i, v i*x i) ≤ L^k *
      ∑ K ∈ univ.powerset, coin v K / L^K.card * Real.exp (∑ i ∈ K, x i) := by
  have hl : 0 < L := by linarith
  have t := weighted_exponential h h' (fun i => x i - Real.log L)
  have he : ∑ i, v i*x i ≤ k * Real.log L + ∑ i, v i * (x i - Real.log L) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    linarith [mul_le_mul_of_nonneg_right hs (Real.log_nonneg hL)]
  apply (Real.exp_le_exp.mpr he).trans
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log hl]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply t.trans_eq
  refine sum_congr rfl fun K _ => ?_
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Real.exp_sub,Real.exp_nat_mul,Real.exp_log hl]
  ring

end XuGap.Su2Construction.Exchange
end

/-! Weighted energy bounds with the original positive normalization and no inflation of the per-site constant. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} {x : Ω → I → ℝ} {v : I → ℝ} {L : ℝ}

def Moment (μ : Measure Ω) (W : Ω → ℝ) (x : Ω → I → ℝ) (L : ℝ) : Prop :=
  ∀ K : Finset I, Integrable (fun w => Real.exp (∑ i ∈ K, x w i) * W w) μ ∧
    (∫ w, Real.exp (∑ i ∈ K, x w i) * W w ∂μ) ≤ L^K.card * ∫ w, W w ∂μ

theorem fractional (h : ∀ i, 0 ≤ v i) (h' : ∀ i, v i ≤ 1)
    (hL : 1 ≤ L) {k : ℕ} (hs : ∑ i, v i ≤ k)
    (hw : ∀ w, 0 ≤ W w) (hm : Moment μ W x L)
    {F : Ω → ℝ} (hf : AEStronglyMeasurable F μ) (hb : ∀ w, ‖F w‖ ≤
      Real.exp (∑ i, v i*x w i) * W w) :
    Integrable F μ ∧ (∫ w, F w ∂μ) ≤ L^k * ∫ w, W w ∂μ := by
  let S : Finset (Finset I) := univ.powerset
  let f := fun K : Finset I => fun w => coin v K / L^K.card *
    (Real.exp (∑ i ∈ K, x w i) * W w)
  have hL' : 0 < L := by linarith
  have hint (K : Finset I) (_ : K ∈ S) : Integrable (f K) μ :=
    ((hm K).1).const_mul _
  have hi := (integrable_finset_sum S hint).const_mul (L^k)
  have hn (w) : ‖F w‖ ≤ L^k * ∑ K ∈ S, f K w := by
    apply (hb w).trans
    apply (mul_le_mul_of_nonneg_right (shifted_exponential h h' hL hs (x w)) (hw w)).trans_eq
    simp only [S,f,mul_assoc,sum_mul]
  have ha := hi.mono' hf (Eventually.of_forall hn)
  refine ⟨ha,(integral_mono ha hi fun w => (le_abs_self _).trans (hn w)).trans ?_⟩
  rw [integral_const_mul,integral_finset_sum _ hint]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    (∑ K ∈ S, ∫ w, f K w ∂μ) ≤ ∑ K ∈ S, coin v K * ∫ w, W w ∂μ := by
      refine sum_le_sum fun K _ => ?_
      unfold f
      rw [integral_const_mul]
      apply (mul_le_mul_of_nonneg_left (hm K).2
        (div_nonneg (coin_nonneg h h' K) (by positivity))).trans_eq
      rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    _ = _ := by rw [← sum_mul,coin_sum,one_mul]

end XuGap.Su2Construction.Exchange
end

/-! Uniform transport of the temperature by row and column bounds. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {R : I → I → ℝ} {A t : ℝ}

/-- Entrywise upper bounds for the inverse transformation on the real
three-vectors. Rows and columns do not have to be equal. -/
structure RowColumn (R : I → I → ℝ) (A : ℝ) : Prop where
  pos : 0 < A
  nonneg : ∀ i j, 0 ≤ R i j
  row : ∀ i, ∑ j, R i j ≤ A
  column : ∀ j, ∑ i, R i j ≤ A

def fraction (R : I → I → ℝ) (A : ℝ) (K : Finset I) (j : I) :=
  (∑ i ∈ K, R i j) / A

omit [DecidableEq I] in
theorem fractional_weights (h : RowColumn R A) (K : Finset I) :
    (∀ j, 0 ≤ fraction R A K j) ∧ (∀ j, fraction R A K j ≤ 1) ∧
    ∑ j, fraction R A K j ≤ (K.card:ℝ) := by
  unfold fraction
  refine ⟨fun j => div_nonneg (sum_nonneg fun i _ => h.nonneg i j) h.pos.le,?_,?_⟩
  · intro j
    exact (div_le_one h.pos).mpr ((sum_le_univ_sum_of_nonneg (fun i => h.nonneg i j)).trans
      (h.column j))
  rw [← sum_div,div_le_iff₀ h.pos,sum_comm,← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun i _ => h.row i)

omit [DecidableEq I] in
theorem row_square (h : RowColumn R A) (i : I) (x : I → ℝ) :
    (∑ j, R i j * x j)^2 ≤ A * ∑ j, R i j * (x j)^2 := by
  have hi := sum_mul_sq_le_sq_mul_sq univ (fun j => Real.sqrt (R i j))
    (fun j => Real.sqrt (R i j) * x j)
  simp only [mul_pow,← mul_assoc,← sq,Real.sq_sqrt (h.nonneg i _)] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (h.row i) (sum_nonneg fun j _ =>
    mul_nonneg (h.nonneg i j) (sq_nonneg _)))

omit [DecidableEq I] in
theorem spread (h : RowColumn R A) (K : Finset I) (ht : 0 ≤ t)
    {x y : I → ℝ} (hy : ∀ i, |y i| ≤ ∑ j, R i j * x j) :
    (t / A^2) * (∑ i ∈ K, (y i)^2) ≤
      ∑ j, fraction R A K j * (t * (x j)^2) := by
  have ha := h.pos
  have hh (i : I) := (sq_le_sq.mpr ((hy i).trans (le_abs_self _))).trans (row_square h i x)
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun i (_ : i ∈ K) => hh i))
    (by positivity : 0 ≤ t/A^2)).trans_eq
  rw [← mul_sum,sum_comm,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul,fraction]
  field_simp
  ring

end XuGap.Su2Construction.Exchange
end

/-! Uniformity under the inverse whitening map, needed only on the support of the original density. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {γ : Measure Y} [Fintype E] {b : E → (I → Y) → ℝ} {u : Y → ℝ} {y : Z → ℝ}
    {R : I → I → ℝ} {A t L : ℝ} {x : (I → Y) → I → ℝ}

theorem temperature (h : RowColumn R A) (ht : 0 ≤ t) (hL : 1 ≤ L)
    (hu : Measurable u) (hw : ∀ e, Measurable (b e)) (hp : ∀ e w, 0 ≤ b e w)
    (hm : Moment (reference I γ) (full b) (fun w j => t * (x w j)^2) L)
    (hc : ∀ w, 0 < full b w → ∀ i, |u (w i)| ≤ ∑ j, R i j * x w j) :
    ExponentialMoment γ b u (t / A^2) L := by
  intro K
  have hpos (w) : 0 ≤ full b w := prod_nonneg (fun e _ => hp e w)
  obtain ⟨h₁,h₂,h₃⟩ := fractional_weights h K
  have he : Measurable (energy u K) :=
    K.measurable_sum fun i _ => (hu.comp (measurable_pi_apply i)).pow_const 2
  have hd : Measurable (full b) := univ.measurable_prod (fun e _ => hw e)
  refine fractional h₁ h₂ hL h₃ hpos hm
    (((measurable_const.mul he).exp).mul hd).aestronglyMeasurable ?_
  intro w
  rw [thermal,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hpos w))]
  rcases (hpos w).eq_or_lt with hz|hz
  · rw [← hz,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (spread h K ht (hc w hz))) hz.le

end XuGap.Su2Construction.Exchange
end

/-! Keep the true density, including chart and hard factors, through the exact change of variables. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ}
    {F : Ω → Ξ} {w : Ω → ℝ} {w' : Ξ → ℝ}

def weighted (μ : Measure Ω) (w : Ω → ℝ) :=
  μ.withDensity (fun z => ENNReal.ofReal (w z))

theorem original_integral (hw : Measurable w) (hp : ∀ z, 0 ≤ w z) (f : Ω → ℝ) :
    (∫ z, f z ∂weighted μ w) = ∫ z, f z * w z ∂μ := by
  rw [weighted,integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul,mul_comm]

theorem original_integrable (hw : Measurable w) (hp : ∀ z, 0 ≤ w z) (f : Ω → ℝ) :
    Integrable f (weighted μ w) ↔ Integrable (fun z => f z * w z) μ := by
  rw [weighted,integrable_withDensity_iff hw.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _)]

theorem transport_density (hw : Measurable w) (hp : ∀ z, 0 ≤ w z)
    (hw' : Measurable w') (hp' : ∀ z, 0 ≤ w' z)
    (h : MeasurePreserving F (weighted μ w) (weighted ν w'))
    {f : Ξ → ℝ} (hf : Measurable f) :
    (Integrable (fun z => f (F z) * w z) μ ↔ Integrable (fun z => f z * w' z) ν) ∧
    (∫ z, f (F z) * w z ∂μ) = ∫ z, f z * w' z ∂ν := by
  constructor
  · rw [← original_integrable hw hp (fun z => f (F z)),← original_integrable hw' hp' f]
    exact h.integrable_comp hf.aestronglyMeasurable
  rw [← original_integral hw hp (fun z => f (F z)),← original_integral hw' hp' f,
    ← h.map_eq,integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

end XuGap.Su2Construction.Exchange
end

/-! Local compression, the density change and inverse coordinate rows suffice for the one-replica exponential bound. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {γ : Measure Y} [Fintype E] {b : E → (I → Y) → ℝ} {u : Y → ℝ} {y : Z → ℝ}
    {R : I → I → ℝ} {A t L : ℝ} {x : (I → Y) → I → ℝ}

variable {A' : I → Finset I} {a r c : ℝ} {ν : Measure (I → Z)}
    {J : Finset I → (I → Z) → ℝ} {W : (I → Z) → ℝ} {F : (I → Y) → I → Z}

omit [DecidableEq I] in
theorem marked_transport (hw : ∀ e, Measurable (b e)) (hp : ∀ e w, 0 ≤ b e w)
    (hW : Measurable W) (hw' : ∀ z, 0 ≤ W z)
    (hf : MeasurePreserving F (weighted (reference I γ) (full b)) (weighted ν W))
    (hy : Measurable y) (h : ∀ K, Integrable (fun z => Real.exp (t * energy y K z) * W z) ν ∧
      (∫ z, Real.exp (t * energy y K z) * W z ∂ν) ≤ L^K.card * ∫ z, W z ∂ν) :
    Moment (reference I γ) (full b) (fun w j => t * (y (F w j))^2) L := by
  have hpos (w) : 0 ≤ full b w := prod_nonneg (fun e _ => hp e w)
  have hd : Measurable (full b) := univ.measurable_prod (fun e _ => hw e)
  have hz := (transport_density hd hpos hW hw' hf (measurable_const (a:=(1:ℝ)))).2
  simp only [one_mul] at hz
  intro K
  have he : Measurable (energy y K) :=
    K.measurable_sum fun i _ => (hy.comp (measurable_pi_apply i)).pow_const 2
  have htrans := transport_density hd hpos hW hw' hf
    (((measurable_const (a:=t)).mul he).exp)
  simp only [← mul_sum,hz]
  exact ⟨htrans.1.mpr (h K).1, htrans.2.le.trans (h K).2⟩

theorem surgery_moment (ht : 0 ≤ t) (hr : t ≤ r) (ha : 0 ≤ a)
    (hw : ∀ e, Measurable (b e)) (hp : ∀ e w, 0 ≤ b e w)
    (hW : Measurable W) (hw' : ∀ z, 0 ≤ W z)
    (hf : MeasurePreserving F (weighted (reference I γ) (full b)) (weighted ν W))
    (hy : Measurable y) (hu : Measurable u)
    (hc : Compress A' y a r c W J) (hj : ∀ C w, 0 ≤ J C w)
    (hi : ∀ C, Integrable (J C) ν)
    (hjac : ∀ C, (∫ w, J C w ∂ν) ≤ ∫ w, W w ∂ν)
    (hsmall : ∀ j, penalty a t r c * 2^(A' j).card ≤ 1)
    (h : RowColumn R A)
    (hcoord : ∀ w, 0 < full b w → ∀ i, |u (w i)| ≤ ∑ j, R i j * y (F w j)) :
    ExponentialMoment γ b u (t / A^2) (Real.exp (t*a)*2) := by
  have hL : 1 ≤ Real.exp (t*a)*2 := by
    linarith [Real.one_le_exp_iff.mpr (mul_nonneg ht ha)]
  exact temperature h ht hL hu hw hp (marked_transport hw hp hW hw' hf hy
    (peierls ht hr ha hy hW hw' hc hj hi hjac hsmall)) hcoord

end XuGap.Su2Construction.Exchange
end
