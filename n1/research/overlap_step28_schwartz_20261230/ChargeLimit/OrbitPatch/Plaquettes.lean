import ChargeLimit.OrbitPatch.Guard

/-! Compare the guarded Wilson product with the unmodified one at a nearby field. The estimate uses the exact number of oriented faces. -/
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

def restricted (R β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) :=
  guard R U * wilsonWeight β c U

lemma restricted_cont (R β : ℝ) (hc : IsCutoff c) (N : ℕ+) :
    Continuous (restricted (N:=N) R β c) :=
  (guard_cont R N).mul (wilsonFamily N β hc).continuous

lemma restricted_nn (R β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) :
    0 ≤ restricted R β c U := mul_nonneg (guard_nn ..) ((wilsonFamily _ _ hc).nonneg _)

lemma restricted_fixed (R β : ℝ) (hc : IsCutoff c) :
    Fixed (restricted (N:=N) R β c) := by
  intro g U
  rw [restricted,restricted,guard_fixed _ _ _]
  exact congrArg (guard R U * ·) ((wilsonFamily _ _ hc).invariant _ _)

def bill (A : Room c) (N : ℕ+) (β r : ℝ) :=
  Real.exp (96 * count N * ((β + A.K) * (4*r)))

theorem Room.product (A : Room c) (hc : IsCutoff c) (hb : 0 ≤ β)
    (hr : 4*r ≤ A.width) (h : dist U Y ≤ r) :
    restricted A.width β c U ≤ bill A N β r * wilsonWeight β c Y := by
  have hp : 0 ≤ wilsonWeight β c Y := (wilsonFamily _ _ hc).nonneg _
  rw [restricted]
  by_cases hu : guard A.width U = 0
  · rw [hu,zero_mul]
    exact mul_nonneg (Real.exp_pos _).le hp
  refine (mul_le_of_le_one_left ((wilsonFamily _ _ hc).nonneg U)
    (guard_le ..)).trans ?_
  change wilsonWeight β c U ≤ _
  rw [Bulk.product β hc,Bulk.product β hc,bill,mul_left_comm _ (Bulk.fieldFactor _ _)]
  apply mul_le_mul_of_nonneg_left _ (Bulk.factor_pos _ _).le
  have he : 96 * (count N:ℝ) = (faces N).card := by rw [Bulk.face_count]; push_cast; rfl
  rw [he,Real.exp_nat_mul,← Finset.prod_const,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => Bulk.atom_nn hc _ _) fun p _ =>
    A.atom hc hb (guard_support A.pos hu p) (loop_dist p h) hr

end ChargeLimit.OrbitPatch
