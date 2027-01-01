import ChargeLimit.OrbitPatch.Admitted

/-! The lower integral is paid in the original pure normalization. -/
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

theorem source_ge (hc : IsCutoff c) (N : ℕ+) (hb : 0 ≤ β) (hd : 0 < δ)
    (hr : 8*δ ≤ A.width) (h : 2 ≤ Real.exp (β*(2*δ)) * Gibbs.mass (2*δ)) :
    1/2 * pure N β δ c ≤ ∫ V, source A β (2*δ) V ∂law (Edge N) := by
  have hw := restricted_cont A.width β hc N
  have hi := restricted_fixed (N:=N) A.width β hc
  refine (retained_le hc N hb hd hr h).trans_eq ?_
  have he := marginal_integral hw hi (captured_cont β (2*δ) N)
  exact he.symm.trans (insert (marginal_cont hw) (marginal_fixed hw hi)
    (clip_cont (β * count N) (8*(2*δ)) N)).symm

lemma source_support (hd : 0 < δ) (h : source A β (2*δ) V ≠ 0) :
    dist V 1 < 16*δ :=
  (clip_support (by positivity : 0 < 8*(2*δ)) (left_ne_zero_of_mul h)).trans_eq (by ring)

lemma target_support (hR : 0 < R) (h : target β R c V ≠ 0) :
    dist V 1 ≤ R := (clip_support hR (left_ne_zero_of_mul h)).le

end ChargeLimit.OrbitPatch
