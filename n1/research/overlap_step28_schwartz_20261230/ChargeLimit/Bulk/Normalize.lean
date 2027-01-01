import ChargeLimit.Bulk.Share

/-! Cut numerator and vacuum on the identical physical event, with the original Berezin orientation. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}
open ChargeLimit.Finite Ordered
open Contact (weighted)
open scoped SchwartzMap
variable {k : ℕ} {O : GaugeField (N*2) → Grassmann N}
open Cubes
variable {L : Regulators}
variable {w : ℕ → ℝ}

def sliced (H : Estimates c) (β q : ℝ) (O : GaugeField (N*2) → Grassmann N) :=
  ∫ U in (outside H N β q)ᶜ, weighted β c O U ∂gaugeMeasure (N*2)

lemma sliced_vacuum (H : Estimates c) (N : ℕ+) (β q : ℝ) (hc : IsCutoff c) :
    sliced H β q (fun _ : GaugeField (N*2) => 1) =
      (↑(∫ U in (outside H N β q)ᶜ, Contact.density β c U ∂gaugeMeasure (N*2)) : ℂ) *
        massIntegral N := by
  simp only [sliced,Contact.weighted_one β hc,integral_mul_const,integral_complex_ofReal]

theorem denominator (H : Estimates c) (β q : ℝ) (hc : IsCutoff c)
    (O : GaugeField (N*2) → Grassmann N) :
    kept H β q O / (share H N β q : ℂ) =
      sliced H β q O / sliced H β q (fun _ : GaugeField (N*2) => 1) := by
  have hp := (Minor.comparison N β hc).1
  rw [sliced_vacuum H N β q hc,share,Complex.ofReal_div,kept,piece,
    div_div_div_cancel_right₀ (by exact_mod_cast hp.ne' : (fermionic N β c:ℂ) ≠ 0),
    div_div,mul_comm (massIntegral N)]
  rfl

theorem sliced_ne (H : Estimates c) (N : ℕ+) (hc : IsCutoff c)
    (hb : 2*H.threshold ≤ β) (hq : 0 < q) :
    sliced H β q (fun _ : GaugeField (N*2) => 1) ≠ 0 := by
  have he := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hq))).trans_le
    (share_bounds H hc N hb q).1
  rw [sliced_vacuum H N β q hc]
  rw [share,lt_div_iff₀ (Minor.comparison N β hc).1,zero_mul] at he
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr he.ne') mass_ne

end ChargeLimit.Bulk
