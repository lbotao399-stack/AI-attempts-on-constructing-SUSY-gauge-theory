import ChargeLimit.ShellProduct
import ChargeLimit.ShellSmear

/-! The scalar input at order k involves just k+3 measurements.
The external cost can be checked directly on its rows. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Separated
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}

variable {P : Regulators} {f g : ℕ → ℝ}

def Moments (P : Regulators) (k : ℕ) : Prop :=
  ∀ j ≤ k+2, Slow P (fun n => ScalarMass.mean (P.N n) (P.β n) P.c j)

def Letters (P : Regulators) (l : Fin k → Paper.Field) : Prop :=
  Slow P (fun n => Minor.total (P.Z n) l)

theorem Moments.cost (h : P.Scaling) (hm : Moments P k) {q : ℕ} (hq : q ≤ k+1) :
    Slow P (fun n => ScalarMass.cost (P.N n) (P.β n) P.c q) := by
  unfold ScalarMass.cost
  refine (Slow.constant h _).mul ?_
  exact Slow.finite_sum h (Finset.range (q+2))
    (F:=fun j n => ScalarMass.mean (P.N n) (P.β n) P.c j) fun j hj =>
      hm j (by rw [Finset.mem_range] at hj; omega)

theorem Letters.of_rows (h : P.Scaling) (l : Fin k → Paper.Field)
    (he : ∀ i m, Slow P (fun n => ‖P.Z n (l i) m‖)) : Letters P l := by
  refine Slow.finite_prod h Finset.univ
    (F:=fun i n => Minor.budget (P.Z n) (l i)) fun i _ => ?_
  exact Slow.finite_sum h Finset.univ
    (F:=fun m n => ‖P.Z n (l i) m‖ * Minor.cost m) fun m _ =>
      (he i m).mul (Slow.constant h _)

theorem Slow.limit (h : P.Scaling) {c : ℝ} (hf : Tendsto f atTop (𝓝 c)) : Slow P f := by
  intro ε he
  have ht := (Slow.constant h 1) ε he
  simp only [one_mul] at ht
  simpa only [mul_zero] using hf.mul ht

end ChargeLimit.Separated
