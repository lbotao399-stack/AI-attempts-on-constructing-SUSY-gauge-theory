import VacuumStress.Visits

/-! At most one native quadratic reading per radius. A failed normalization forces a positive eventual mean after clipping. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumStress

set_option maxHeartbeats 600000

open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) (cover : pointLabels C) {K : TensorBasis V}
    {z : ℕ → Momentum} (hz : DenseRange z)

def active (z : ℕ → Momentum) (e : Test K ↪ ℕ) (n : ℕ) (i : Test K) : Prop :=
  e i = padicValNat 2 n ∧ clearance (z i.2.2.2) < (n:ℝ)

def slot (C : MultipletChart Z F) (κ : ℝ) (z : ℕ → Momentum)
    (t : ℝ) (e : Test K ↪ ℕ) (n : ℕ) : ℝ :=
  if h : ∃ i, active z e n i then min 1 (cost C κ K z t h.choose n) else 0

omit [MeasurableSpace Λ] in
theorem slot_active (κ t : ℝ) {e : Test K ↪ ℕ} {n : ℕ} {i : Test K} (h : active z e n i) :
    slot C κ z t e n = min 1 (cost C κ K z t i n) := by
  have hx : ∃ j, active z e n j := ⟨i,h⟩
  rw [slot,dif_pos hx,e.injective (hx.choose_spec.1.trans h.1.symm)]

omit [MeasurableSpace Λ] in
theorem slot_bounds (κ : ℝ) {t : ℝ} (ht : 0 ≤ t) (e : Test K ↪ ℕ) (n : ℕ) :
    slot C κ z t e n ∈ Icc (0:ℝ) 1 := by
  unfold slot
  split
  · exact ⟨le_min zero_le_one (square_nonneg J ht _),min_le_left _ _⟩
  · exact ⟨le_rfl,zero_le_one⟩

include P in
theorem slot_zero {κ : ℝ} (h : weakNormalization C κ) (t : ℝ) (e : Test K ↪ ℕ) (n : ℕ) :
    slot C κ z t e n = 0 := by
  unfold slot
  split
  · rename_i hx
    rw [cost_zero P h t hx.choose hx.choose_spec.2,min_eq_right zero_le_one]
  · rfl

include P cover hz in
theorem stream_lower {κ t : ℝ} (ht : 0 ≤ t) (e : Test K ↪ ℕ) (h : ¬weakNormalization C κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      (n:ℝ) * δ ≤ ∑ l ∈ Finset.range n, slot C κ z t e l := by
  obtain ⟨i,ε,hε,hi⟩ := witness P cover hz K ht h
  refine ⟨min 1 ε / (4*2^(e i)), by positivity,
    visit_mass (fun n => (slot_bounds κ ht e n).1) (by positivity) (e i) ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hi
  filter_upwards [eventually_ge_atTop N,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (clearance (z i.2.2.2)))] with k hk hc
  have hv := visit_ge (e i) k
  have ha : active z e (visit (e i) k) i :=
    ⟨(visit_code (e i) k).symm,hc.trans_le (by exact_mod_cast hv)⟩
  rw [slot_active κ t ha]
  exact min_le_min le_rfl (hN _ (hk.trans hv))

#print axioms XuGap.VacuumStress.active
#print axioms XuGap.VacuumStress.slot
#print axioms XuGap.VacuumStress.slot_active
#print axioms XuGap.VacuumStress.slot_bounds
#print axioms XuGap.VacuumStress.slot_zero
#print axioms XuGap.VacuumStress.stream_lower

end XuGap.VacuumStress
