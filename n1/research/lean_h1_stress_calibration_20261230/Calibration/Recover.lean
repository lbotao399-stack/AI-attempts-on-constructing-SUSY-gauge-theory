import Calibration.Match
import Calibration.Collapse

/-! Pairwise approximate fitting is equivalent to one nonzero coefficient for the original compact word tests. -/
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

variable {D : ℕ → H →L[ℂ] H}

include P in
theorem entry_exact {κ : ℝ} (h : weakNormalization C κ) (i : Test K)
    {n : ℕ} (hn : clearance (z i.2.2.2) < (n:ℝ)) : entry C κ K z i n = 0 :=
  cleared_zero P h _ _ hn

include P in
theorem pairs_of_word {κ : ℝ} (h : weakNormalization C κ) : pairs C K z D := by
  apply exact_pairs (κ:=κ)
  intro i
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (clearance (z i.2.2.2)))] with n hn
  exact entry_exact P h i hn

include P cover hz in
theorem word_of_values {κ : ℝ} (h : ∀ i m u, value C K z κ i m u = 0) :
    weakNormalization C κ := by
  apply (tests_iff (K:=K) P cover hz κ (identity_resolves J)).mp
  intro p k j i ε hε N
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop N).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (clearance (z i))))).exists
  refine ⟨n,hn,?_⟩
  rw [defect_eq (labels_parity P.label) _ _ _ hn']
  have he := identified P hz h (p,k,j,i) hn'
  change ‖(1 : H →L[ℂ] H) (observedColumn C K z κ (p,k,j,i) n)‖ < ε
  rwa [he,map_zero,norm_zero]

include P cover hz in
theorem recover (hD : resolves J D) :
    pairs C K z D ↔ ∃ κ : ℝ, κ ≠ 0 ∧ weakNormalization C κ := by
  constructor
  · intro h
    obtain ⟨κ,hκ⟩ := match_values P hz hD h
    exact choose_nonzero P (word_of_values P cover hz hκ)
  · rintro ⟨κ,_,hκ⟩
    exact pairs_of_word P hκ

#print axioms XuGap.Calibration.entry_exact
#print axioms XuGap.Calibration.pairs_of_word
#print axioms XuGap.Calibration.word_of_values
#print axioms XuGap.Calibration.recover

end XuGap.Calibration
