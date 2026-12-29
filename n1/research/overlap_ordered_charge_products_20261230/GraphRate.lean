import Mathlib

/-!
# A family of bounds stable under fixed losses of energy derivatives

B bounds the growth of smaller localized insertions. We keep arbitrary
finite powers of B available for use by the factors to the left.
-/
noncomputable section
open Filter
namespace LocalCharge
variable {I E : Type} [AddCommGroup E] [Module ℂ E]

structure Gauge (E : Type) [AddCommGroup E] [Module ℂ E] where
  p : ℕ → E → ℝ
  nonneg : ∀ k v, 0 ≤ p k v
  zero : ∀ k, p k 0 = 0
  add : ∀ k v w, p k (v+w) ≤ p k v + p k w
  scalar : ∀ k (c : ℂ) v, p k (c • v) = ‖c‖ * p k v

variable (P : Gauge E) (f : Filter I) (B r : I → ℝ)

/-- Uniform graph estimate with all finite losses. -/
def Gauge.Small (x : I → E) : Prop :=
  ∀ k m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in f, B i ^ m * P.p k (x i) ≤ C * r i

/-- A polynomial cost in the smaller scale, for each output graph seminorm. -/
def Gauge.Moderate (A : I → Module.End ℂ E) : Prop :=
  ∀ k, ∃ l m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ i in f, ∀ v, P.p k (A i v) ≤ C * B i ^ m * P.p l v

variable {P f B r}

theorem Gauge.Moderate.act (hB : ∀ᶠ i in f, 0 ≤ B i)
    {A} (a : P.Moderate f B A) {x : I → E} (h : P.Small f B r x) :
    P.Small f B r (fun i => A i (x i)) := by
  intro k n
  obtain ⟨l, m, C, hc, bound⟩ := a k
  obtain ⟨D, hd, hx⟩ := h l (n+m)
  refine ⟨C*D, mul_nonneg hc hd, ?_⟩
  filter_upwards [bound, hx, hB] with i ha hi hb
  calc
    _ ≤ B i ^ n * (C * B i ^ m * P.p l (x i)) :=
      mul_le_mul_of_nonneg_left (ha _) (pow_nonneg hb _)
    _ = C * (B i ^ (n+m) * P.p l (x i)) := by rw [pow_add]; ring
    _ ≤ _ := by rw [mul_assoc C D]; exact mul_le_mul_of_nonneg_left hi hc

#print axioms LocalCharge.Gauge
#print axioms LocalCharge.Gauge.Small
#print axioms LocalCharge.Gauge.Moderate
#print axioms LocalCharge.Gauge.Moderate.act
end LocalCharge
