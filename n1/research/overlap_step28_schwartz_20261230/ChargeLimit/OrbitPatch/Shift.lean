import ChargeLimit.OrbitPatch.Move

/-! The cost for changing gauge weights and the exact fiber density is independent of any lower singular-value bound. -/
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

def price (A : Room c) (N : ℕ+) (β s : ℝ) :=
  Real.exp (2 * (β * count N) * s) * bill A N β s

lemma price_pos (A : Room c) (N : ℕ+) (β s : ℝ) : 0 < price A N β s :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

lemma clip_shift (δ : ℝ) (hb : 0 ≤ β) (hr : 0 < R) (hw : dist W 1 ≤ R/2)
    (h : dist V W ≤ s) :
    clip (β * count N) (8*δ) V ≤ Real.exp (2 * (β * count N) * s) * clip (β * count N) R W := by
  have he : clip (β * count N) R W = density (β * count N) W := by
    rw [clip,Bulk.full hr hw,one_mul]
  rw [he]
  exact (clip_le ..).trans (change (by positivity) h)

theorem shift (A : Room c) (hc : IsCutoff c) (hb : 0 ≤ β) (hr : 0 < R)
    (hs : 4*s ≤ A.width) (hw : dist W 1 ≤ R/2) (h : dist V W ≤ s) :
    source A β δ V * pf W ≤ price A N β s * target β R c W := by
  rcases le_total (pf W) 0 with hp|hp
  · exact (mul_nonpos_of_nonneg_of_nonpos (source_nn hc ..) hp).trans
      (mul_nonneg (price_pos ..).le (target_nn hc ..))
  have hu : 0 ≤ marginal (restricted A.width β c) V :=
    integral_nonneg fun _ => restricted_nn _ _ hc _
  have ht := mul_le_mul (clip_shift δ hb hr hw h) (A.marginal hc hb hs h)
    hu (mul_nonneg (Real.exp_pos _).le (clip_nn ..))
  refine (mul_le_mul_of_nonneg_right ht hp).trans_eq ?_
  rw [price,target,Thermal.Signed.density,pf]
  ring

end ChargeLimit.OrbitPatch
