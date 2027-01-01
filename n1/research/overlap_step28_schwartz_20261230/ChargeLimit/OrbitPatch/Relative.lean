import ChargeLimit.OrbitPatch.Law
import ChargeLimit.FlatPressure.Uniform
import ChargeLimit.Brillouin.Endpoint

/-! The only extra input for the reverse massless inequality is an upper bound on the pure cost of the admitted event. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.OrbitPatch

open Haar (Links law Edge)
open Force (chord)
open Bulk (count rotations bump)
variable {N : ℕ+} {r s t β δ R L : ℝ} {g h : Links (Lattice N)}
  {V W : GaugeField N} {a b u v : SU2} {f k : GaugeField N → ℝ}
open Force (loop tr energy faces)
open TreeHaar (fill Free)
variable {c : SU2 → ℝ} {U Y : GaugeField (N*2)} {p : Force.Face N} {F : Links (Free N)}
open Minor (fermionic bosonic)
open LocalHaar (Space put get)
open Fluctuation (pf)
variable {A : Room c} {D : ℕ} {X : Space (Edge N)} {H : NearRay.Disk}
  {B : LocalHaar.Window}
open FlatDet (reference)
open NearRay (toll)
variable {M : Window}
variable {x y z : ℝ}

open FlatPressure (excess)

lemma growth_div (N : ℕ+) (x β : ℝ) :
    growth N x β / count N = (1/x^2 + 1/count N) * (1+Real.log β) := by
  rw [growth,size,mul_div_right_comm,add_div,mul_div_cancel_right₀ _ (Bulk.Vpos _).ne',
    inv_pow,one_div,one_div]

theorem Law.lower (L : Law c) (hc : IsCutoff c) (hx : L.start ≤ x) (hb : x^2 ≤ β)
    {q : ℝ} (hp : bosonic N β c ≤ Real.exp q * pure N β x⁻¹ c) :
    -(q / count N + L.K * (growth N x β / count N)) ≤ excess N β c 0 := by
  have hρ := FlatDet.reference_pos (opposite N) le_rfl zero_le_one
  have hz := (Minor.comparison N β hc).1
  have hw := Bulk.pure_pos N β hc
  have he := mul_le_mul_of_nonneg_left hp hρ.le
  rw [mul_left_comm] at he
  have ht := he.trans (mul_le_mul_of_nonneg_left (L.compare N hx hb) (Real.exp_pos _).le)
  have hh := Real.log_le_log (mul_pos hρ hw) ht
  rw [Real.log_mul hρ.ne' hw.ne',Real.log_mul (Real.exp_pos _).ne'
    (mul_pos (Real.exp_pos _) hz).ne',Real.log_mul (Real.exp_pos _).ne' hz.ne',
    Real.log_exp,Real.log_exp] at hh
  rw [excess,MassBound.partition_zero _ _ hc,← mul_div_assoc,← add_div,← neg_div]
  exact div_le_div_of_nonneg_right (by linarith only [hh]) (Bulk.Vpos _).le

end ChargeLimit.OrbitPatch
