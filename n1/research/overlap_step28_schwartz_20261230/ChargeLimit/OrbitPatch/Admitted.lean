import ChargeLimit.OrbitPatch.Admit

/-! An admissible fine representative puts the two-link product within twice its radius. The exact fine integral retains at least half its admitted mass. -/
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

lemma doubled (h : U ∈ admitted (N*2) δ) : fermionLinks U ∈ admitted N (2*δ) := by
  obtain ⟨g,hg⟩ := h
  have hd := dist_nonneg.trans hg
  refine ⟨g ∘ fineSite,?_⟩
  rw [← links_gauge]
  have hh (e : Edge (N*2)) : chord (gaugeTransform g U e) ≤ δ := by
    rw [← id_dist]
    exact (dist_le_pi_dist (gaugeTransform g U) 1 e).trans hg
  refine (dist_pi_le_iff (by positivity)).mpr fun e => ?_
  rw [Pi.one_apply,id_dist,fermionLinks,two_mul]
  exact (Forest.su.mul ..).trans (add_le_add (hh _) (hh _))

def retained (A : Room c) (β δ : ℝ) (U : GaugeField (N*2)) :=
  captured β (2*δ) (fermionLinks U) * restricted A.width β c U

theorem retained_le (hc : IsCutoff c) (N : ℕ+) (hb : 0 ≤ β) (hd : 0 < δ)
    (hr : 8*δ ≤ A.width) (h : 2 ≤ Real.exp (β*(2*δ)) * Gibbs.mass (2*δ)) :
    1/2 * pure N β δ c ≤ ∫ U, retained A β δ U ∂gaugeMeasure (N*2) := by
  have hs : Continuous (retained (N:=N) A β δ) :=
    ((captured_cont ..).comp links_continuous).mul (restricted_cont _ _ hc _)
  have hi := hs.integrable_of_hasCompactSupport (μ:=gaugeMeasure (N*2))
    (HasCompactSupport.of_compactSpace _)
  have hp : ∀ U, 0 ≤ retained A β δ (N:=N) U :=
    fun U => mul_nonneg (captured_nn ..) (restricted_nn _ _ hc U)
  rw [pure,← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s:=admitted (N*2) δ) hi (Eventually.of_forall hp))
  refine setIntegral_mono_on ((Minor.pure_integrable N β hc).const_mul _).integrableOn
    hi.integrableOn (compact (N*2) δ).measurableSet fun U hu => ?_
  rw [retained,restricted,small_guard A.pos hr hu,one_mul]
  exact mul_le_mul_of_nonneg_right (orbit hb (by positivity) (doubled hu) h)
    ((wilsonFamily N β hc).nonneg _)

end ChargeLimit.OrbitPatch
