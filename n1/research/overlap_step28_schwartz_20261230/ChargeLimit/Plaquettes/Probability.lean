import ChargeLimit.Plaquettes.Lower

/-! Vacuum probability is evaluated with the original massless denominator. Use pointwise tests before integrating over a measurable event. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}
open Haar (Edge)
open Bulk (dir rank vertices pivots square changeAt hit miss pivot)
variable {e f : Edge (N*2)}
open Gibbs (kernel gaussian)
variable {w : SU2 → ℝ} {b : Bool}
variable {σ : Equiv.Perm (Fin 4)} {a : Paper.Lattice (N*2)}
variable {z : SU2} {R : ℝ}

def prob (β : ℝ) (c : SU2 → ℝ) (E : Set (GaugeField (N*2))) :=
  (∫ U in E, Contact.density β c U ∂gaugeMeasure (N*2)) / fermionic N β c

lemma markov (β : ℝ) (hc : IsCutoff c) {E : Set (GaugeField (N*2))}
    (hm : MeasurableSet E) {F : GaugeField (N*2) → ℝ} (hf : Continuous F)
    (hn : ∀ U, 0 ≤ F U) (h : ∀ U ∈ E, t ≤ F U) :
    t * prob β c E ≤ mean β c F := by
  have hi := integrable β hc hf
  rw [prob,mean,← mul_div_assoc,← integral_const_mul]
  refine div_le_div_of_nonneg_right ?_ (Minor.comparison N β hc).1.le
  refine le_trans ?_ (setIntegral_le_integral (s:=E) hi
    (Eventually.of_forall fun U => mul_nonneg (hn U) (Contact.density_nonneg hc U)))
  exact setIntegral_mono_on ((Contact.density_integrable N β hc).const_mul _).integrableOn
    hi.integrableOn hm fun U hu => mul_le_mul_of_nonneg_right (h U hu) (Contact.density_nonneg hc U)

def near (β t : ℝ) (z : SU2) (b : Bool) (y : Paper.Lattice (N*2)) (i j : Fin 4) :=
  {U | width β t * variance z b y i j U ≤ 1}

lemma near_measurable (β t : ℝ) (z : SU2) (b : Bool) (y : Paper.Lattice (N*2)) (i j : Fin 4) :
    MeasurableSet (near β t z b y i j) :=
  (isClosed_le (continuous_const.mul (variance_cont z b y i j)) continuous_const).measurableSet

end ChargeLimit.Plaquettes
