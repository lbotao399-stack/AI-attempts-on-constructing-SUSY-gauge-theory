import ChargeLimit.OrbitPatch.Weights

/-! The set of fine fields admitting one uniformly small representative is compact. Gauge choices need no measurable selection. -/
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

def admitted (N : ℕ+) (δ : ℝ) : Set (GaugeField N) :=
  {V | ∃ g, dist (gaugeTransform g V) 1 ≤ δ}

lemma compact (N : ℕ+) (δ : ℝ) : IsCompact (admitted N δ) := by
  let S := {x : Links (Lattice N) × GaugeField N | dist (gaugeTransform x.1 x.2) 1 ≤ δ}
  have hc : IsClosed S := isClosed_le ((Bulk.gauge_cont N).dist continuous_const) continuous_const
  have he : admitted N δ = Prod.snd '' S := by
    ext V
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨(g,V),hg,rfl⟩
    rintro ⟨⟨g,W⟩,hg,rfl⟩
    exact ⟨g,hg⟩
  rw [he]
  exact hc.isCompact.image continuous_snd

lemma small_guard (hR : 0 < R) (hr : 8*δ ≤ R) (h : U ∈ admitted (N*2) δ) :
    guard R U = 1 := by
  obtain ⟨g,hg⟩ := h
  rw [← guard_fixed R g U]
  apply guard_full hR
  have hh (e : Edge (N*2)) : chord (gaugeTransform g U e) ≤ δ := by
    rw [← id_dist]
    exact (dist_le_pi_dist (gaugeTransform g U) 1 e).trans hg
  exact fun p => (Bulk.small_loop hh p).trans (by linarith only [hr])

def pure (N : ℕ+) (β δ : ℝ) (c : SU2 → ℝ) :=
  ∫ U in admitted (N*2) δ, wilsonWeight β c U ∂gaugeMeasure (N*2)

end ChargeLimit.OrbitPatch
