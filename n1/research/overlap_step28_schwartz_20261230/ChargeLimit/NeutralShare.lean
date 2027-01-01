import ChargeLimit.NeutralUniform
import ChargeLimit.NeutralEquivalent
import ChargeLimit.NeutralBudget

/-! A joint upper bound after normalization. It is enough to control
the product of the scalar, external and relative current costs. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Neutral
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}
open Separated (ward Slow smear radius SpaceGap series)
open Susceptibility (Window)

variable {P : Regulators} {l : Fin 1 → Paper.Field} {u v d : ℕ → ℂ} {e : Option Bool}
  {g : 𝓢(Points 2,ℂ)} {K : Set (Points 2)} {α : Fin 4} {r : Fin 2}

def share (P : Regulators) (l : Fin 1 → Paper.Field) (u d : ℕ → ℂ) (n : ℕ) :=
  Curvature.cost (P.N n) (P.β n) P.c * Minor.total (P.Z n) l * (‖u n‖/‖d n‖)

lemma scale (h : P.Scaling) (hs : Slow P (share P l u d)) {z : ℂ}
    {f : ℕ → ℂ} (hf : Tendsto f atTop (𝓝 z)) :
    Slow P (share P l (fun n => u n * f n) d) := by
  apply Susceptibility.vary (hs.mul (Slow.limit h hf.norm))
  refine Eventually.of_forall fun n => ?_
  simp only [share,norm_mul]
  ring

theorem paid (h : P.Scaling) (hw : Window P)
    (hu : Slow P (share P l u d)) (hv : Slow P (share P l v d)) (α : Fin 4) :
    Slow P (expense P u v d l α) := by
  have hs := ((Slow.constant h 4).mul (Slow.reciprocal h)).mul
    ((hu.mul (Slow.constant h (Cross.linkCost α 1 1))).add
    (hv.mul (Slow.constant h (Cross.spinCost α 1 1 1))))
  apply hs.mono
  · exact hw.mono fun n hn => div_nonneg
      (mul_nonneg (norm_nonneg _) (amount_nonneg _ _ _ h.cutoff hn _ _ _)) (norm_nonneg _)
  filter_upwards [hw,h.coupling.eventually (eventually_ge_atTop 1)] with n hn hb
  refine (budget (u n) (v n) (d n) (h.positive n) hb h.cutoff hn (P.Z n) l α).trans_eq ?_
  unfold share
  ring

end ChargeLimit.Neutral
