import Su2Exchange.Connectivity

/-! Labeled law enlarged by one ball per bad site, counting each of these balls only once. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable [DecidableEq E] {X : E → Finset I} {B : I → Finset I} {L G : Finset E}
    {T : Finset I} {b : E → Mask I → ℝ} {q : E → ℝ}

/-- Every label outside the controlled class is paid for by one of the
actual bad sites. Its whole support must be inside that site's ball. -/
def Covers (X : E → Finset I) (B : I → Finset I) (G : Finset E) (T : Finset I) : Prop :=
  ∀ e ∉ G, ∃ i ∈ T, X e ⊆ B i

def enlarged (G : Finset E) (T : Finset I) (L : Finset E) :=
  (L ∩ G).disjSum T

omit [DecidableEq I] in
theorem cover_connection (h : Covers X B G T) (L : Finset E) (i : I) :
    cluster X L i ⊆ cluster (Sum.elim X B) (enlarged G T L) i := by
  intro j hj
  apply mem_cluster.mpr
  intro S hs hi
  apply mem_cluster.mp hj S _ hi
  intro e he u hu v hv
  by_cases hg : e ∈ G
  · exact hs (.inl e) (by simp [enlarged,he,hg]) u hu v hv
  obtain ⟨k,hk,hsub⟩ := h e hg
  exact hs (.inr k) (by simp [enlarged,hk]) u (hsub hu) v (hsub hv)

variable [Fintype E]

def total (b : E → Mask I → ℝ) := ∑ a, mass b univ a

def layer (b : E → Mask I → ℝ) (G : Finset E) (T : Finset I) (S : Finset (E ⊕ I)) :=
  ∑ a, ∑ L ∈ (univ : Finset E).powerset,
    if S = enlarged G T L then label b univ L a else 0

theorem layer_pos (hp : ∀ e a, 0 ≤ b e a) (G : Finset E) (T : Finset I) (S : Finset (E ⊕ I)) :
    0 ≤ layer b G T S := by
  apply sum_nonneg
  intro a _
  apply sum_nonneg
  intro L _
  split
  · exact label_pos hp _ _ _
  exact le_rfl

theorem layer_eval (b : E → Mask I → ℝ) (G : Finset E) (T : Finset I)
    (p : Finset (E ⊕ I) → Prop) [DecidablePred p] :
    (∑ S, if p S then layer b G T S else 0) =
      ∑ a, ∑ L ∈ (univ : Finset E).powerset,
        if p (enlarged G T L) then label b univ L a else 0 := by
  rw [← sum_filter]
  unfold layer
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro L _
  simp

theorem layer_total (b : E → Mask I → ℝ) (G : Finset E) (T : Finset I) :
    ∑ S, layer b G T S = total b := by
  simpa only [if_true,all_labels,total] using layer_eval b G T (fun _ => True)

theorem layer_connects (hp : ∀ e a, 0 ≤ b e a) (h : Covers X B G T) (i j : I) :
    connectedMass X b univ i j ≤
      ∑ S, if j ∈ cluster (Sum.elim X B) S i then layer b G T S else 0 := by
  rw [layer_eval b G T (fun S => j ∈ cluster (Sum.elim X B) S i)]
  apply sum_le_sum
  intro a _
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun L hl => mem_filter.mpr ⟨(mem_filter.mp hl).1,cover_connection h L i (mem_filter.mp hl).2⟩
  exact fun _ _ _ => label_pos hp _ _ _

end XuGap.Su2Construction.Exchange
end

/-! Simultaneously prescribe controlled open labels and covering balls before integration. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable [DecidableEq E] {X : E → Finset I} {B : I → Finset I} {L G : Finset E}
    {T : Finset I} {b : E → Mask I → ℝ} {q : E → ℝ}

variable [Fintype E]

omit [DecidableEq E] in
theorem total_pos (hp : ∀ e a, 0 ≤ b e a) : 0 ≤ total b :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => mul_nonneg (hp _ _) (hp _ _)

theorem layer_force (hp : ∀ e a, 0 ≤ b e a) (hq : ∀ e, 0 ≤ q e)
    (h : ∀ e ∈ G, ∀ a, opened b e a ≤ q e * doubled b e a)
    (T : Finset I) (K : Finset (E ⊕ I)) :
    (∑ S, if K ⊆ S then layer b G T S else 0) ≤
      (∏ e ∈ K.toLeft, q e) * (if K.toRight ⊆ T then total b else 0) := by
  rw [layer_eval b G T (fun S => K ⊆ S)]
  by_cases ht : K.toRight ⊆ T
  · rw [if_pos ht]
    by_cases hg : K.toLeft ⊆ G
    · unfold total
      rw [mul_sum]
      apply sum_le_sum
      intro a _
      have he (L : Finset E) : K ⊆ enlarged G T L ↔ K.toLeft ⊆ L := by
        rw [enlarged,subset_disjSum,subset_inter_iff]
        simp only [ht,hg,and_true]
      simp only [he]
      rw [← sum_filter]
      exact force_bound (subset_univ _) hp a q fun e he => h e (hg he) a
    have he (L : Finset E) : ¬ K ⊆ enlarged G T L :=
      fun hl => hg ((subset_disjSum.mp hl).1.trans inter_subset_right)
    simp only [if_neg (he _),sum_const_zero]
    exact mul_nonneg (prod_nonneg fun _ _ => hq _) (total_pos hp)
  have he (L : Finset E) : ¬ K ⊆ enlarged G T L :=
    fun hl => ht (subset_disjSum.mp hl).2
  simp [he,ht]

theorem layer_orientations (h : Depends X b) (hp : ∀ e a, 0 ≤ b e a)
    {f g : Mask I → ℂ} {d r : I → ℝ}
    (hf : Oscillation f d) (hg : Oscillation g r) (hc : Covers X B G T) :
    ‖paired (mass b univ) f g univ‖ ≤
      ∑ i, ∑ j, d i * r j *
        ∑ S, if j ∈ cluster (Sum.elim X B) S i then layer b G T S else 0 := by
  apply (orientation_bound h hp hf hg univ).trans
  have hd (i : I) : 0 ≤ d i := by
    simpa using (norm_nonneg _).trans (hf {i} (fun _ => false))
  have hr (j : I) : 0 ≤ r j := by
    simpa using (norm_nonneg _).trans (hg {j} (fun _ => false))
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (layer_connects hp hc i j) (mul_nonneg (hd i) (hr j))

end XuGap.Su2Construction.Exchange
end

/-! Every label and every covering event is measurable, even with discontinuous hard constraints. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → E → Mask I → ℝ} {U : Ω → Finset E} {V : Ω → Finset I}
    {X : E → Finset I} {B : I → Finset I} {q : E → ℝ} {p : I → ℝ}
    {ρ : I → I → ℝ} {A t : ℝ}

theorem measurable_min (h : ∀ e a, Measurable fun x => F x e a) (e : E) :
    Measurable fun x => least (F x) e := by
  apply measurable_of_Iio
  intro r
  have he : (fun x => least (F x) e) ⁻¹' Set.Iio r =
      ⋃ a, {x | doubled (F x) e a < r} := by
    ext x
    simp [least,inf'_lt_iff]
  rw [he]
  exact MeasurableSet.iUnion fun a =>
    measurableSet_lt ((h e a).mul (h e (toggle univ a))) measurable_const

variable [DecidableEq E] [Fintype E]

theorem measurable_label (h : ∀ e a, Measurable fun x => F x e a) (L : Finset E)
    (a : Mask I) : Measurable fun x => label (F x) univ L a := by
  unfold label opened
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro e _
    exact ((h e a).mul (h e (toggle univ a))).sub (measurable_min h e)
  apply Finset.measurable_prod
  exact fun e _ => measurable_min h e

omit [DecidableEq I] in
theorem measurable_enlarged (hu : ∀ e, MeasurableSet {x | e ∈ U x})
    (hv : ∀ i, MeasurableSet {x | i ∈ V x}) (L : Finset E) (S : Finset (E ⊕ I)) :
    MeasurableSet {x | S = enlarged (U x) (V x) L} := by
  have he : {x | S = enlarged (U x) (V x) L} =
      ⋂ k, {x | k ∈ S ↔ k ∈ enlarged (U x) (V x) L} := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iInter,Finset.ext_iff]
  rw [he]
  apply MeasurableSet.iInter
  intro k
  apply measurableSet_setOf.mpr
  apply Measurable.iff measurable_const
  cases k with
  | inl e =>
    simp only [enlarged,inl_mem_disjSum,mem_inter]
    exact measurable_const.and (measurableSet_setOf.mp (hu e))
  | inr i =>
    simp only [enlarged,inr_mem_disjSum]
    exact measurableSet_setOf.mp (hv i)

theorem layer_integrable (hp : ∀ x e a, 0 ≤ F x e a)
    (h : ∀ e a, Measurable fun x => F x e a)
    (hu : ∀ e, MeasurableSet {x | e ∈ U x}) (hv : ∀ i, MeasurableSet {x | i ∈ V x})
    (hint : Integrable (fun x => total (F x)) μ) (S : Finset (E ⊕ I)) :
    Integrable (fun x => layer (F x) (U x) (V x) S) μ := by
  apply hint.mono'
  · apply Measurable.aestronglyMeasurable
    unfold layer
    apply Finset.measurable_sum
    intro a _
    apply Finset.measurable_sum
    intro L _
    exact Measurable.ite (measurable_enlarged hu hv L S)
      (measurable_label h L a) measurable_const
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (layer_pos (hp x) _ _ _),← layer_total _ (U x) (V x)]
  exact single_le_sum (fun R _ => layer_pos (hp x) (U x) (V x) R) (mem_univ S)

end XuGap.Su2Construction.Exchange
end

/-! Integrate the true label weights and bound every finite simultaneous edge event. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → E → Mask I → ℝ} {U : Ω → Finset E} {V : Ω → Finset I}
    {X : E → Finset I} {B : I → Finset I} {q : E → ℝ} {p : I → ℝ}
    {ρ : I → I → ℝ} {A t : ℝ}

variable [DecidableEq E] [Fintype E]

/-- The tail test is under the full doubled weight, with a common mass A.
There is no conditional probability given an exterior field. -/
structure Comparison (μ : Measure Ω) (F : Ω → E → Mask I → ℝ)
    (U : Ω → Finset E) (V : Ω → Finset I) (X : E → Finset I) (B : I → Finset I)
    (A : ℝ) (q : E → ℝ) (p : I → ℝ) : Prop where
  positive : ∀ x e a, 0 ≤ F x e a
  measurable : ∀ e a, Measurable fun x => F x e a
  integrable : Integrable (fun x => total (F x)) μ
  controlled : ∀ e, MeasurableSet {x | e ∈ U x}
  bad : ∀ i, MeasurableSet {x | i ∈ V x}
  depends : ∀ x, Depends X (F x)
  covers : ∀ x, Covers X B (U x) (V x)
  size : ∀ x, ∀ e ∈ U x, ∀ a, opened (F x) e a ≤ q e * doubled (F x) e a
  nonnegative : 0 ≤ A ∧ (∀ e, 0 ≤ q e) ∧ (∀ i, 0 ≤ p i)
  tail : ∀ K, (∫ x, if K ⊆ V x then total (F x) else 0 ∂μ) ≤ A * ∏ i ∈ K, p i

def integrated (μ : Measure Ω) (F : Ω → E → Mask I → ℝ) (U : Ω → Finset E)
    (V : Ω → Finset I) (S : Finset (E ⊕ I)) :=
  ∫ x, layer (F x) (U x) (V x) S ∂μ

theorem event_integrable (hc : Comparison μ F U V X B A q p)
    (P : Finset (E ⊕ I) → Prop) [DecidablePred P] :
    Integrable (fun x => ∑ S, if P S then layer (F x) (U x) (V x) S else 0) μ := by
  apply integrable_finset_sum
  intro S _
  by_cases h : P S
  · simp only [if_pos h]
    exact layer_integrable hc.positive hc.measurable hc.controlled hc.bad hc.integrable S
  simp only [if_neg h]
  exact integrable_zero _ _ _

theorem event_integral (hc : Comparison μ F U V X B A q p)
    (P : Finset (E ⊕ I) → Prop) [DecidablePred P] :
    (∫ x, ∑ S, if P S then layer (F x) (U x) (V x) S else 0 ∂μ) =
      ∑ S, if P S then integrated μ F U V S else 0 := by
  simp only [← Finset.sum_filter]
  exact integral_finset_sum _ fun S _ =>
    layer_integrable hc.positive hc.measurable hc.controlled hc.bad hc.integrable S

omit [DecidableEq E] in
theorem bad_integrable (hc : Comparison μ F U V X B A q p) (K : Finset I) :
    Integrable (fun x => if K ⊆ V x then total (F x) else 0) μ := by
  have hs : MeasurableSet {x | K ⊆ V x} := by
    have he : {x | K ⊆ V x} = ⋂ i ∈ K, {x | i ∈ V x} := by
      ext x
      simp [Finset.subset_iff]
    rw [he]
    exact MeasurableSet.biInter K.countable_toSet (fun i _ => hc.bad i)
  apply (hc.integrable.indicator hs).congr
  exact Eventually.of_forall fun x => by
    by_cases h : K ⊆ V x <;> simp [Set.indicator,h]

theorem prescribed (hc : Comparison μ F U V X B A q p) :
    Forced (integrated μ F U V) A (Sum.elim q p) := by
  intro K
  rw [← event_integral hc (fun S => K ⊆ S)]
  apply (integral_mono (event_integrable hc _) ((bad_integrable hc K.toRight).const_mul
    (∏ e ∈ K.toLeft, q e)) (fun x => layer_force (hc.positive x) hc.nonnegative.2.1
      (hc.size x) (V x) K)).trans
  rw [integral_const_mul,prod_sum_eq_prod_toLeft_mul_prod_toRight]
  apply (mul_le_mul_of_nonneg_left (hc.tail K.toRight)
    (prod_nonneg (s:=K.toLeft) fun e _ => hc.nonnegative.2.1 e)).trans
  simp only [Sum.elim_inl,Sum.elim_inr]
  exact le_of_eq (by ring)

end XuGap.Su2Construction.Exchange
end
