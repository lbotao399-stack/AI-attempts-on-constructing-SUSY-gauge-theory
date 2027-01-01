import ChargeLimit.OrbitPatch.Integral
import ChargeLimit.NearRay.Haar

/-! The restricted pure integral and the original massless target, both on measured coarse links. Each includes its orbit density. -/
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

def source (A : Room c) (β δ : ℝ) (V : GaugeField N) :=
  clip (β * count N) (8*δ) V * marginal (restricted A.width β c) V

def target (β R : ℝ) (c : SU2 → ℝ) (V : GaugeField N) :=
  clip (β * count N) R V * Thermal.Signed.density β c V

lemma source_cont (hc : IsCutoff c) (A : Room c) (β δ : ℝ) (N : ℕ+) :
    Continuous (source (N:=N) A β δ) :=
  (clip_cont ..).mul (marginal_cont (restricted_cont _ _ hc N))

lemma target_cont (hc : IsCutoff c) (β R : ℝ) (N : ℕ+) : Continuous (target (N:=N) β R c) :=
  (clip_cont ..).mul (Bulk.marginal β hc)

lemma source_nn (hc : IsCutoff c) (A : Room c) (β δ : ℝ) (V : GaugeField N) :
    0 ≤ source A β δ V :=
  mul_nonneg (clip_nn ..) (integral_nonneg fun _ => restricted_nn _ _ hc _)

lemma target_nn (hc : IsCutoff c) (β R : ℝ) (V : GaugeField N) : 0 ≤ target β R c V :=
  mul_nonneg (clip_nn ..) (Thermal.Signed.density_nn _ hc _)

theorem target_le (hc : IsCutoff c) (N : ℕ+) (β R : ℝ) :
    (∫ V, target β R c V ∂law (Edge N)) ≤ fermionic N β c :=
  (bound (Bulk.marginal β hc) (Bulk.invariant β hc)
    (Thermal.Signed.density_nn β hc) _ _).trans_eq (Bulk.marginal_vacuum N β hc)

end ChargeLimit.OrbitPatch
