import Calibration.Cost

/-! Cofinal smallness of the reconstructed loss is equivalent to exact normalization. Failure has a two-test witness that works at all sufficiently late radii. -/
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

def accurate (C : MultipletChart Z F) (K : TensorBasis V) (z : ℕ → Momentum) (t : ℝ) : Prop :=
  ∀ i j : Test K, ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ n ≥ N, ∃ m ≥ N, loss C K z t i j n m < ε

theorem small_parts {a b ε : ℝ} (hp : 0 < ε) (h : a^2 + b^2 < ε^2) :
    a < ε ∧ b < ε :=
  ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg a]⟩

include P in
theorem accurate_pairs (ht : 0 ≤ t) (h : accurate C K z t) :
    pairs C K z (fun _ => heat J (t/2)) := by
  intro i j ε hε N
  have clear (x : Test K) : ∀ᶠ n : ℕ in atTop, clearance (z x.2.2.2) < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨A,hA⟩ := eventually_atTop.1 ((eventually_ge_atTop N).and ((clear i).and (clear j)))
  obtain ⟨n,hn,m,hm,he⟩ := h i j (ε^2) (by positivity) A
  obtain ⟨r,hr⟩ := attains P ht (hA n hn).2.1 (hA m hm).2.2
  exact ⟨r,n,(hA n hn).1,m,(hA m hm).1,small_parts hε (hr.trans_lt he)⟩

include P in
theorem accurate_of_word (ht : 0 ≤ t) {κ : ℝ} (h : weakNormalization C κ) :
    accurate C K z t := by
  intro i j ε hε N
  obtain ⟨n,hn,hi,hj⟩ := ((eventually_ge_atTop N).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (clearance (z i.2.2.2)))).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (clearance (z j.2.2.2)))))).exists
  exact ⟨n,hn,n,hn,(loss_zero P ht hi hj h).trans_lt hε⟩

include P cover hz in
theorem criterion (ht : 0 ≤ t) :
    accurate C K z t ↔ ∃ κ : ℝ, κ ≠ 0 ∧ weakNormalization C κ := by
  constructor
  · exact fun h => (recover P cover hz (heat_resolves J (show 0 ≤ t/2 by positivity))).mp (accurate_pairs P ht h)
  · rintro ⟨κ,_,h⟩
    exact accurate_of_word P ht h

include P cover hz in
theorem obstruction (K : TensorBasis V) (ht : 0 ≤ t)
    (h : ¬∃ κ : ℝ, κ ≠ 0 ∧ weakNormalization C κ) :
    ∃ i j : Test K, ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ n ≥ N, ∀ m ≥ N, ε ≤ loss C K z t i j n m := by
  have hf := mt (criterion (K:=K) P cover hz ht).mp h
  unfold accurate at hf
  push_neg at hf
  exact hf

#print axioms XuGap.Calibration.accurate
#print axioms XuGap.Calibration.small_parts
#print axioms XuGap.Calibration.accurate_pairs
#print axioms XuGap.Calibration.accurate_of_word
#print axioms XuGap.Calibration.criterion
#print axioms XuGap.Calibration.obstruction

end XuGap.Calibration
