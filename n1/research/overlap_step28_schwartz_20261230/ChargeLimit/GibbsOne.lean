import ChargeLimit.CoordinateTheorem

/-! Reduction of product cap masses and Gaussian moments to one copy of the article Haar law. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

def cap (r : ℝ) := {g : SU2 | chord g < r}
def mass (r : ℝ) := haar.real (cap r)
def kernel (s : ℝ) (g : SU2) := Real.exp (-s * chord g ^ 2)
def gaussian (s : ℝ) := ∫ g, kernel s g ∂haar

lemma continuous_chord : Continuous chord := (continuous_subtype_val.sub continuous_const).norm
lemma cap_measurable (r : ℝ) : MeasurableSet (cap r) :=
  (isOpen_lt continuous_chord continuous_const).measurableSet

lemma volumes (E : Type) [Fintype E] (hr : 0 < r) :
    Laplace.volumeAt E r = mass r ^ Fintype.card E := by
  have he : Laplace.cap (1:Links E) r = univ.pi (fun _ : E => cap r) := by
    ext F
    rw [Laplace.cap_one hr]
    simp only [Set.mem_pi,Set.mem_univ,forall_const,cap,mem_setOf_eq]
  rw [Laplace.volumeAt,he,law,Measure.real,Measure.pi_pi,ENNReal.toReal_prod,
    Finset.prod_const,Finset.card_univ]
  rfl

lemma volume (hr : 0 < r) : Laplace.volumeAt Unit r = mass r := by
  rw [volumes Unit hr,Fintype.card_unit,pow_one]

lemma cap_mass (F : Links E) (hr : 0 < r) :
    (law E).real (Laplace.cap F r) = mass r ^ Fintype.card E := by
  rw [← volumes E hr,Measure.real,Laplace.mass F hr]
  rfl

lemma mass_pos (hr : 0 < r) : 0 < mass r := by
  rw [← volume hr]
  by_contra! h
  have h1 := Laplace.small_ball Unit hr
  exact (pow_pos hr _).not_ge (h1.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))

lemma doubling (hr : 0 < r) (hR : 0 < R) :
    mass (R*r) ≤ (2*R+1)^Laplace.dim Unit * mass r := by
  rw [← volume (mul_pos hR hr),← volume hr]
  exact Laplace.doubling _ hr hR

lemma kernel_int (s : ℝ) : Integrable (kernel s) haar :=
  (show Continuous (kernel s) from (continuous_const.mul (continuous_chord.pow 2)).rexp).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma kernel_le (hs : 0 ≤ s) (g : SU2) : kernel s g ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sq_nonneg _))

lemma centered (s : ℝ) (h : SU2) :
    (∫ g : SU2, Real.exp (-s * ‖g.val - h.val‖^2) ∂haar) = gaussian s := by
  rw [← integral_mul_left_eq_self _ h]
  apply integral_congr_ae
  exact Eventually.of_forall fun g => by
    change Real.exp (-s * ‖h.val * g.val - h.val‖^2) = kernel s g
    rw [Laplace.move,kernel]

end ChargeLimit.Gibbs
