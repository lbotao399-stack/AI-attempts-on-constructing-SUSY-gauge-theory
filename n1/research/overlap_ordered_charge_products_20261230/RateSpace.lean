import GraphRate

/-!
# Calculus of uniform graph estimates
-/
noncomputable section
open Filter
namespace LocalCharge
variable {I E : Type} [AddCommGroup E] [Module ℂ E]

variable {P : Gauge E} {f : Filter I} {B r : I → ℝ} {x y : I → E}

theorem Gauge.Small.congr (hx : P.Small f B r x) (eq : x =ᶠ[f] y) :
    P.Small f B r y := by
  intro k m
  obtain ⟨C, hc, bound⟩ := hx k m
  refine ⟨C, hc, ?_⟩
  filter_upwards [bound, eq] with i hi e
  rw [← e]
  exact hi

theorem Gauge.small_zero : P.Small f B r (fun _ => 0) :=
  fun k _ => ⟨0, le_rfl, Eventually.of_forall fun i => by rw [P.zero k, mul_zero, zero_mul]⟩

theorem Gauge.Small.add (hb : ∀ᶠ i in f, 0 ≤ B i)
    (hx : P.Small f B r x) (hy : P.Small f B r y) : P.Small f B r (fun i => x i + y i) := by
  intro k m
  obtain ⟨C, hc, a⟩ := hx k m
  obtain ⟨D, hd, b⟩ := hy k m
  refine ⟨C+D, add_nonneg hc hd, ?_⟩
  filter_upwards [a, b, hb] with i hi hj hi'
  apply (mul_le_mul_of_nonneg_left (P.add k _ _) (pow_nonneg hi' m)).trans
  rw [mul_add, add_mul]
  exact add_le_add hi hj

theorem Gauge.Small.scale (c : ℂ) (hx : P.Small f B r x) :
    P.Small f B r (fun i => c • x i) := by
  intro k m
  obtain ⟨C, hc, a⟩ := hx k m
  refine ⟨‖c‖*C, mul_nonneg (norm_nonneg _) hc, ?_⟩
  filter_upwards [a] with i hi
  rw [P.scalar, mul_left_comm, mul_assoc ‖c‖]
  exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)

theorem Gauge.Small.restrict {g : Filter I} (hx : P.Small f B r x) (h : g ≤ f) :
    P.Small g B r x := by
  intro k m
  obtain ⟨C, hc, a⟩ := hx k m
  exact ⟨C,hc,a.filter_mono h⟩

theorem Gauge.Small.discard (hx : P.Small f B r x) :
    P.Small f (fun _ => 1) r x := by
  intro k m
  obtain ⟨C, hc, a⟩ := hx k 0
  exact ⟨C,hc,by simpa only [one_pow, pow_zero] using a⟩

#print axioms LocalCharge.Gauge.Small.congr
#print axioms LocalCharge.Gauge.small_zero
#print axioms LocalCharge.Gauge.Small.add
#print axioms LocalCharge.Gauge.Small.scale
#print axioms LocalCharge.Gauge.Small.restrict
#print axioms LocalCharge.Gauge.Small.discard
end LocalCharge
