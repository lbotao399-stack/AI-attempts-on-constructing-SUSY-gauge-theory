import ChargeLimit.OrbitPatch.Room

/-! A continuous gauge-invariant collar around fields with small fine plaquettes. It changes no weight on the inner region. -/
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

def loops (U : GaugeField (N*2)) : Links (Force.Face N) := fun p => loop p U

def guard (R : ℝ) (U : GaugeField (N*2)) := Bulk.bump R (loops U)

lemma loops_cont (N : ℕ+) : Continuous (loops (N:=N)) :=
  continuous_pi fun p => plaquette_continuous p.1 p.2.1 p.2.2

lemma guard_cont (R : ℝ) (N : ℕ+) : Continuous (guard (N:=N) R) :=
  (Bulk.bump_cont _ R).comp (loops_cont N)

lemma guard_nn (R : ℝ) (U : GaugeField (N*2)) : 0 ≤ guard R U := Bulk.bump_nn _ _
lemma guard_le (R : ℝ) (U : GaugeField (N*2)) : guard R U ≤ 1 := Bulk.bump_le _ _

lemma loops_le (hr : 0 ≤ r) :
    dist (loops U) 1 ≤ r ↔ ∀ p, chord (loop p U) ≤ r := by
  rw [dist_pi_le_iff hr]
  exact forall_congr' fun p => by rw [Pi.one_apply,id_dist]; rfl

lemma guard_fixed (R : ℝ) : Fixed (guard (N:=N) R) := by
  intro g U
  have he (r : ℝ) (hr : 0 ≤ r) : dist (loops (gaugeTransform g U)) 1 ≤ r ↔
      dist (loops U) 1 ≤ r := by
    rw [loops_le hr,loops_le hr]
    exact forall_congr' fun p => by
      rw [loop,loop,plaquette_gauge]
      change size _ ≤ r ↔ size _ ≤ r
      rw [size_conj]
  rw [guard,guard,Bulk.bump,Bulk.bump,le_antisymm
    ((he _ dist_nonneg).mpr le_rfl) ((he _ dist_nonneg).mp le_rfl)]

lemma guard_full (hR : 0 < R) (h : ∀ p, chord (loop p U) ≤ R/2) : guard R U = 1 :=
  Bulk.full hR ((loops_le (half_pos hR).le).mpr h)

lemma guard_support (hR : 0 < R) (h : guard R U ≠ 0) (p : Force.Face N) :
    chord (loop p U) ≤ R :=
  (loops_le hR.le).mp (Bulk.supported hR h).le p

end ChargeLimit.OrbitPatch
