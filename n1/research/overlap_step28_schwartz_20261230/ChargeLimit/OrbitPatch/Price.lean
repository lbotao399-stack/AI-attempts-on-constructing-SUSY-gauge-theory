import ChargeLimit.OrbitPatch.Growth

/-! The distortion of the cutoff, gauge density and Wilson exponent has a subextensive logarithm. -/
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

def movement (A : Room c) (M : Window) := (386 + 384*A.K)*M.K

lemma movement_pos (A : Room c) (M : Window) : 0 < movement A M := by
  have := M.lip
  have := A.nonneg
  unfold movement
  positivity

lemma price_bound (A : Room c) (M : Window) (N : ℕ+) (hx : 1 ≤ x) (hb : x^2 ≤ β) :
    Real.log (price A N β (M.K / grid β)) ≤ movement A M * growth N x β := by
  have h := slope N hx hb
  have he := mul_le_mul_of_nonneg_left h.2 (movement_pos A M).le
  rw [price,bill,← Real.exp_add,Real.log_exp]
  refine le_trans ?_ he
  have hs := mul_le_mul_of_nonneg_left h.1 (mul_nonneg A.nonneg M.lip.le)
  unfold movement
  simp only [div_eq_mul_inv] at hs ⊢
  linarith only [hs]

lemma log_mesh (hb : 1 ≤ β) :
    Real.log (48*(grid β:ℝ))+1 ≤ 98*(1+Real.log β) := by
  have hp := grid_pos (zero_lt_one.trans_le hb)
  have hu : 48*(grid β:ℝ) ≤ 96*β^2 := by linarith only [grid_le hb]
  have hh := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by norm_num : (96:ℝ) ≠ 0)
    (sq_pos_of_pos (zero_lt_one.trans_le hb)).ne',Real.log_pow,Nat.cast_ofNat] at hh
  linarith only [hh,Real.log_nonneg hb,Real.log_le_sub_one_of_pos (show (0:ℝ)<96 by norm_num)]

end ChargeLimit.OrbitPatch
