import ChargeLimit.HaarWeight
import ChargeLimit.HaarWords
import ChargeLimit.ContactAnomaly

/-! The original Berezin numerator with the Wilson weight integrated
over the discarded links first. This does not divide by a Pfaffian. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Haar
variable {D E : Type}

variable {N : ℕ+}

open Contact Finite

theorem eliminate (g : GaugeField (N*2) → ℝ) (Z : Retained N → ℂ)
    (hi : Integrable (fun U => (g U : ℂ) * Z (retain U)) (gaugeMeasure (N*2))) :
    (∫ U, (g U : ℂ) * Z (retain U) ∂gaugeMeasure (N*2)) =
      ∫ X, (marginal g X : ℂ) * Z X ∂product N := by
  refine (disintegrate hi).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [retain_rebuild,integral_mul_const,integral_complex_ofReal,marginal]

def transform (O : GaugeField (N*2) → Grassmann N) (X : Retained N) : Grassmann N :=
  O (rebuild (trivialField (N*2)) X)

def reduced (β : ℝ) (c : SU2 → ℝ) (P : Retained N → Grassmann N) : ℂ :=
  ∫ X, (actionWeight β c X : ℂ) * reading (opposite N) X.1 (P X) ∂product N

def Exposed (O : GaugeField (N*2) → Grassmann N) : Prop :=
  ∀ ⦃U V⦄, squares U = squares V → O U = O V

lemma Exposed.value {O : GaugeField (N*2) → Grassmann N} (ho : Exposed O)
    (U : GaugeField (N*2)) : transform O (retain U) = O U :=
  ho (squares_rebuild _ _)

theorem numerator (β : ℝ) (c : SU2 → ℝ) {O : GaugeField (N*2) → Grassmann N}
    (ho : Exposed O) (hi : Integrable (weighted β c O) (gaugeMeasure (N*2))) :
    latticeIntegral β c O = reduced β c (transform O) := by
  let Z := fun X : Retained N => reading (opposite N) X.1 (transform O X)
  have he : weighted β c O =
      fun U => (wilsonWeight β c U : ℂ) * Z (retain U) := by
    funext U
    unfold Z
    rw [ho.value]
    rfl
  have hh := eliminate (wilsonWeight β c) Z (he ▸ hi)
  rw [← he] at hh
  exact hh

end ChargeLimit.Haar
