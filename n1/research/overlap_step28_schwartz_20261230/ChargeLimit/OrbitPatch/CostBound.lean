import ChargeLimit.OrbitPatch.Price

/-! The sampling, displacement, and orbit costs are controlled by one explicit multiple of the common growth scale. -/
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

def tune (H : NearRay.Disk) (M : Window) := H.K * (M.C*16)^2 + 2

lemma tune_pos (H : NearRay.Disk) (M : Window) : 0 < tune H M := by
  have := H.good
  unfold tune
  positivity

lemma tune_le (H : NearRay.Disk) (M : Window) (N : ℕ+) (x : ℝ) :
    H.K * amplitude M x⁻¹ ^ 2 * count N + 2 ≤ tune H M * size N x := by
  have he : 0 ≤ H.K * (M.C*16)^2 := mul_nonneg H.good.le (sq_nonneg _)
  have hu : 0 ≤ x⁻¹^2 * count N := by positivity
  unfold tune size amplitude
  linarith only [he,hu]

lemma toll_bound (H : NearRay.Disk) (M : Window) (N : ℕ+) (hx : 1 ≤ x) (hb : x^2 ≤ β) :
    Real.log (toll H N (amplitude M x⁻¹) (grid β)) ≤ (98*tune H M + 12) * growth N x β := by
  have hs := beta_one hx hb
  have hd := grid_pos (zero_lt_one.trans_le hs)
  have ht := Real.log_nonneg (show (1:ℝ) ≤ 48*(grid β:ℝ) by
    linarith only [show (1:ℝ) ≤ grid β by exact_mod_cast hd])
  have hp := tune_pos H M
  have hq := zero_lt_one.trans_le (size_ge N x)
  have h := slope N hx hb
  refine (NearRay.log_toll _ _ _ hd).trans ?_
  have he := mul_le_mul (tune_le H M N x) (log_mesh hs) (by positivity) (by positivity)
  have hl := h.1.trans h.2
  rw [add_mul (98*tune H M) 12]
  exact add_le_add (he.trans_eq (by rw [growth]; ring))
    ((mul_div_assoc (12:ℝ) (count N:ℝ) (grid β:ℝ)).le.trans (mul_le_mul_of_nonneg_left hl (by norm_num)))

end ChargeLimit.OrbitPatch
