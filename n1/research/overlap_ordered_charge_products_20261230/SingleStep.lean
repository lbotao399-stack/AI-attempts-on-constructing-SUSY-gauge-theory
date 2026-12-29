import GaugeTransport
import LocalCurrent
import LocalProfiles

/-!
# Reduction of a single step to the vacuum estimate
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {g : ℕ → Test} {n : I → ℕ} {B r : I → ℝ} {S : Set (I → Test)}

def diffRow (T : Theory) (g : ℕ → Test) (q : Row) (n : I → ℕ) :
    Family I T.U.smooth := fun i => error T g q (n i)

theorem row_small (h : Inputs T p R g) (q : Row)
    (nonneg : ∀ᶠ i in f, 0 ≤ B i)
    (cost : ∀ m : ℕ, ∀ᶠ i in f, B i ^ m * weight p (R (n i)) ≤ r i) :
    (graph T).Small f B r (fun i => diffRow T g q n i T.Ω) := by
  refine Gauge.charge_error nonneg cost ?_
  intro k
  obtain ⟨C, hc, hv⟩ := h.vacuum q k
  refine ⟨C,hc,Eventually.of_forall fun i => ?_⟩
  simpa only [diffRow, error, LinearMap.sub_apply, row_vacuum h.rules q, sub_zero]
    using hv (n i)

theorem row_step (h : Inputs T p R g) (q : Row)
    (nonneg : ∀ᶠ i in f, 0 ≤ B i)
    (cost : ∀ m : ℕ, ∀ᶠ i in f, B i ^ m * weight p (R (n i)) ≤ r i)
    (growth : ∀ A ∈ alphabet T S, (graph T).Moderate f B A)
    (locality : Stabilizes T f S (diffRow T g q n)) :
    Step (graph T) f B r T.Ω (alphabet T S) (diffRow T g q n) :=
  ⟨nonneg, growth, locality.slide, row_small h q nonneg cost⟩

#print axioms LocalCharge.diffRow
#print axioms LocalCharge.row_small
#print axioms LocalCharge.row_step
end LocalCharge
