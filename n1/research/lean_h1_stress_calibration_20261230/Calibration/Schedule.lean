import Calibration.Cost
import VacuumStress.Readout

/-! An injective numbering of ordered pairs makes a single deterministic schedule. Read both tests at the same radius once both supports clear. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.Calibration

set_option maxHeartbeats 600000

open XuGap.VacuumStress
open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) (cover : pointLabels C) {K : TensorBasis V}
    {z : ℕ → Momentum} (hz : DenseRange z)
variable {t : ℝ}

abbrev Menu (K : TensorBasis V) := Test K × Test K

theorem menu_exists (K : TensorBasis V) [Countable K.L.copy] :
    Nonempty (Menu K ↪ ℕ) := by
  obtain ⟨e⟩ := numbering K
  letI : Countable (Test K) := Function.Injective.countable e.injective
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (Menu K)
  exact ⟨⟨f,hf⟩⟩

def scheduled (z : ℕ → Momentum) (e : Menu K ↪ ℕ) (n : ℕ) (b : Menu K) : Prop :=
  e b = padicValNat 2 n ∧ clearance (z b.1.2.2.2) < (n:ℝ) ∧
    clearance (z b.2.2.2.2) < (n:ℝ)

def traceLoss (C : MultipletChart Z F) (z : ℕ → Momentum)
    (t : ℝ) (e : Menu K ↪ ℕ) (n : ℕ) : ℝ :=
  if h : ∃ b, scheduled z e n b then
    min 1 (loss C K z t h.choose.1 h.choose.2 n n) else 0

omit [MeasurableSpace Λ] in
theorem scheduled_eq {e : Menu K ↪ ℕ} {n : ℕ} {b : Menu K} (h : scheduled z e n b) :
    traceLoss C z t e n = min 1 (loss C K z t b.1 b.2 n n) := by
  have hx : ∃ a, scheduled z e n a := ⟨b,h⟩
  rw [traceLoss,dif_pos hx,e.injective (hx.choose_spec.1.trans h.1.symm)]

include P in
theorem trace_bounds (ht : 0 ≤ t) (e : Menu K ↪ ℕ) (n : ℕ) :
    traceLoss C z t e n ∈ Icc (0:ℝ) 1 := by
  unfold traceLoss
  split
  · rename_i hx
    exact ⟨le_min zero_le_one (loss_nonneg P ht hx.choose_spec.2.1 hx.choose_spec.2.2),
      min_le_left _ _⟩
  · exact ⟨le_rfl,zero_le_one⟩

include P in
theorem trace_zero (ht : 0 ≤ t) (e : Menu K ↪ ℕ)
    {κ : ℝ} (h : weakNormalization C κ) (n : ℕ) : traceLoss C z t e n = 0 := by
  unfold traceLoss
  split
  · rename_i hx
    rw [loss_zero P ht hx.choose_spec.2.1 hx.choose_spec.2.2 h,min_eq_right zero_le_one]
  · rfl

#print axioms XuGap.Calibration.Menu
#print axioms XuGap.Calibration.menu_exists
#print axioms XuGap.Calibration.scheduled
#print axioms XuGap.Calibration.traceLoss
#print axioms XuGap.Calibration.scheduled_eq
#print axioms XuGap.Calibration.trace_bounds
#print axioms XuGap.Calibration.trace_zero

end XuGap.Calibration
