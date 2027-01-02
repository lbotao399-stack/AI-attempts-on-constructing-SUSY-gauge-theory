import Su2Exchange.Integrated

/-! Annealed connection decay under the whole doubled density, including the bad balls. -/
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

def linkMass (X : E → Finset I) (B : I → Finset I) (F : Ω → E → Mask I → ℝ)
    (U : Ω → Finset E) (V : Ω → Finset I) (i j : I) (x : Ω) :=
  ∑ S, if j ∈ cluster (Sum.elim X B) S i then layer (F x) (U x) (V x) S else 0

omit [MeasurableSpace Ω] in
theorem link_between (hp : ∀ x e a, 0 ≤ F x e a) (X : E → Finset I) (B : I → Finset I)
    (U : Ω → Finset E) (V : Ω → Finset I) (i j : I) (x : Ω) :
    0 ≤ linkMass X B F U V i j x ∧ linkMass X B F U V i j x ≤ total (F x) := by
  unfold linkMass
  rw [← sum_filter,← layer_total _ (U x) (V x)]
  exact ⟨sum_nonneg fun _ _ => layer_pos (hp x) _ _ _,
    sum_le_univ_sum_of_nonneg fun _ => layer_pos (hp x) _ _ _⟩

theorem link_integral (hc : Comparison μ F U V X B A q p)
    (ht : 0 ≤ t) (hd : ∀ i, ρ i i = 0)
    (htri : ∀ i j k, ρ i k ≤ ρ i j + ρ j k)
    (hrow : ∀ i, Row (Sum.elim X B) (Sum.elim q p) ρ (2*t) i ≤ 1) (i j : I) :
    Integrable (linkMass X B F U V i j) μ ∧
    (∫ x, linkMass X B F U V i j x ∂μ) ≤ A * Real.exp (-(2*t) * ρ i j) := by
  have hp : ∀ h, 0 ≤ Sum.elim q p h := by
    rintro (e|s)
    · exact hc.nonnegative.2.1 e
    exact hc.nonnegative.2.2 s
  have hw : ∀ L, 0 ≤ integrated μ F U V L := fun L =>
    integral_nonneg fun x => layer_pos (hc.positive x) (U x) (V x) L
  unfold linkMass
  refine ⟨event_integrable hc (fun S => j ∈ cluster (Sum.elim X B) S i),?_⟩
  rw [event_integral hc (fun S => j ∈ cluster (Sum.elim X B) S i)]
  exact connection hc.nonnegative.1 hp (by positivity) hd htri hrow hw (prescribed hc) i j

end XuGap.Su2Construction.Exchange
end

/-! Fourth moments pay for both observable oscillations without conditional estimates. -/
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

variable {r : Ω → I → ℝ} {M : ℝ}

def Moments (μ : Measure Ω) (F : Ω → E → Mask I → ℝ) (r : Ω → I → ℝ) (A M : ℝ) : Prop :=
  ∀ i, Integrable (fun x => (r x i)^4 * total (F x)) μ ∧
    (∫ x, (r x i)^4 * total (F x) ∂μ) ≤ A * M

theorem fourth_order (u v s : ℝ) :
    u * v ≤ Real.exp (-s) * (u^4 + v^4) + Real.exp s := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos s)
  rw [mul_add,← mul_assoc (Real.exp s) (Real.exp (-s)),← Real.exp_add,add_neg_cancel,Real.exp_zero]
  nlinarith [sq_nonneg (u^2-v^2),sq_nonneg (u*v-Real.exp s),
    sq_nonneg (u*v),sq_nonneg (Real.exp s)]

def envelope (X : E → Finset I) (B : I → Finset I)
    (F : Ω → E → Mask I → ℝ) (U : Ω → Finset E) (V : Ω → Finset I)
    (r : Ω → I → ℝ) (ρ : I → I → ℝ) (t : ℝ) (i j : I) (x : Ω) :=
  Real.exp (-(t * ρ i j)) *
      ((r x i)^4 * total (F x) + (r x j)^4 * total (F x)) +
    Real.exp (t * ρ i j) * linkMass X B F U V i j x

theorem envelope_bound (hc : Comparison μ F U V X B A q p)
    (r : Ω → I → ℝ) (ρ : I → I → ℝ) (t : ℝ) (i j : I) (x : Ω) :
    r x i * r x j * linkMass X B F U V i j x ≤ envelope X B F U V r ρ t i j x := by
  have hl := link_between hc.positive X B U V i j x
  apply (mul_le_mul_of_nonneg_right (fourth_order (r x i) (r x j) (t * ρ i j)) hl.1).trans
  unfold envelope
  rw [add_mul,mul_assoc,← add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hl.2 (by positivity)) (Real.exp_pos _).le) le_rfl

theorem envelope_integral (hc : Comparison μ F U V X B A q p) (hm : Moments μ F r A M)
    (ht : 0 ≤ t) (hd : ∀ i, ρ i i = 0)
    (htri : ∀ i j k, ρ i k ≤ ρ i j + ρ j k)
    (hrow : ∀ i, Row (Sum.elim X B) (Sum.elim q p) ρ (2*t) i ≤ 1) (i j : I) :
    Integrable (envelope X B F U V r ρ t i j) μ ∧
    (∫ x, envelope X B F U V r ρ t i j x ∂μ) ≤ A * (2*M+1) * Real.exp (-t * ρ i j) := by
  obtain ⟨hi,hi'⟩ := hm i
  obtain ⟨hj,hj'⟩ := hm j
  obtain ⟨hl,hl'⟩ := link_integral hc ht hd htri hrow i j
  have hi2 : Integrable (fun x => Real.exp (-(t * ρ i j)) *
      ((r x i)^4 * total (F x) + (r x j)^4 * total (F x))) μ := (hi.add hj).const_mul _
  have hl2 := hl.const_mul (Real.exp (t * ρ i j))
  refine ⟨hi2.add hl2,?_⟩
  unfold envelope
  rw [integral_add hi2 hl2,integral_const_mul,integral_const_mul,integral_add hi hj]
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hi' hj') (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left hl' (Real.exp_pos _).le)).trans
  rw [mul_left_comm (Real.exp (t * ρ i j)) A,← Real.exp_add,
    show t * ρ i j + -(2*t) * ρ i j = -t * ρ i j by ring,neg_mul]
  exact le_of_eq (by ring)

end XuGap.Su2Construction.Exchange
end

/-! Full two-replica estimate with unbounded site oscillations. -/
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

variable {r : Ω → I → ℝ} {M : ℝ}

variable {f g : Ω → Mask I → ℂ} {d c : I → ℝ}

theorem dominated (hc : Comparison μ F U V X B A q p)
    (hd : ∀ i, 0 ≤ d i) (hc' : ∀ i, 0 ≤ c i)
    (hf : ∀ x, Oscillation (f x) (fun i => d i * r x i))
    (hg : ∀ x, Oscillation (g x) (fun i => c i * r x i))
    (ρ : I → I → ℝ) (t : ℝ) (x : Ω) :
    ‖paired (mass (F x) univ) (f x) (g x) univ‖ ≤
      ∑ i, ∑ j, d i * c j * envelope X B F U V r ρ t i j x := by
  apply (layer_orientations (hc.depends x) (hc.positive x) (hf x) (hg x) (hc.covers x)).trans
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply le_trans _ (mul_le_mul_of_nonneg_left (envelope_bound hc r ρ t i j x)
    (mul_nonneg (hd i) (hc' j)))
  unfold linkMass
  exact le_of_eq (by ring)

/-- The averaged signed two-replica product. Only the two deterministic
site envelopes, the moments and the weighted row bound enter the right side. -/
theorem bilinear (hc : Comparison μ F U V X B A q p) (hm : Moments μ F r A M)
    (ht : 0 ≤ t) (hρ : ∀ i, ρ i i = 0) (htri : ∀ i j k, ρ i k ≤ ρ i j + ρ j k)
    (hrow : ∀ i, Row (Sum.elim X B) (Sum.elim q p) ρ (2*t) i ≤ 1)
    (hd : ∀ i, 0 ≤ d i) (hc' : ∀ i, 0 ≤ c i)
    (hf : ∀ x, Oscillation (f x) (fun i => d i * r x i))
    (hg : ∀ x, Oscillation (g x) (fun i => c i * r x i)) :
    ‖∫ x, paired (mass (F x) univ) (f x) (g x) univ ∂μ‖ ≤
      A * (2*M+1) * ∑ i, ∑ j, d i * c j * Real.exp (-t * ρ i j) := by
  have he := envelope_integral hc hm ht hρ htri hrow
  have h1 (i j : I) : Integrable (fun x => d i * c j * envelope X B F U V r ρ t i j x) μ :=
    (he i j).1.const_mul _
  have h2 (i : I) : Integrable (fun x => ∑ j, d i * c j * envelope X B F U V r ρ t i j x) μ :=
    integrable_finset_sum _ fun j _ => h1 i j
  apply (norm_integral_le_of_norm_le (integrable_finset_sum univ fun i _ => h2 i)
    (Eventually.of_forall (dominated hc hd hc' hf hg ρ t))).trans
  rw [integral_finset_sum _ (fun i _ => h2 i),mul_sum]
  apply sum_le_sum
  intro i _
  rw [integral_finset_sum _ (fun j _ => h1 i j),mul_sum]
  apply sum_le_sum
  intro j _
  rw [integral_const_mul,mul_left_comm (A * (2*M+1))]
  exact mul_le_mul_of_nonneg_left (he i j).2 (mul_nonneg (hd i) (hc' j))

end XuGap.Su2Construction.Exchange
end
