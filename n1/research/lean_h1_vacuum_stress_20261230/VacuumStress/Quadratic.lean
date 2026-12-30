import VacuumStress.Square
import VacuumStress.Native

/-! A common heat time for all tests. Failure has a single witness with an eventual positive lower bound. -/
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

abbrev Test (K : TensorBasis V) := Bool × K.L.indices × HookIdx × ℕ

theorem numbering (K : TensorBasis V) [Countable K.L.copy] :
    Nonempty (Test K ↪ ℕ) := by
  haveI : Countable K.L.indices := by
    unfold SpinLayout.indices SpinLayout.places
    infer_instance
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (Test K)
  exact ⟨⟨e,he⟩⟩

def entry (C : MultipletChart Z F) (κ : ℝ) (K : TensorBasis V)
    (z : ℕ → Momentum) (i : Test K) (n : ℕ) : H :=
  defect C κ (C.label i.1 (K.basis i.2.1)) i.2.2.1 (z i.2.2.2) n

def cost (C : MultipletChart Z F) (κ : ℝ) (K : TensorBasis V)
    (z : ℕ → Momentum) (t : ℝ) (i : Test K) (n : ℕ) : ℝ :=
  square J t (entry C κ K z i n)

def thermal (C : MultipletChart Z F) (κ : ℝ) (K : TensorBasis V)
    (z : ℕ → Momentum) (t : ℝ) : Prop :=
  ∀ i : Test K, ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, cost C κ K z t i n < ε

include P in
theorem cost_zero {κ : ℝ} (h : weakNormalization C κ) (t : ℝ)
    (i : Test K) {n : ℕ} (hn : clearance (z i.2.2.2) < (n:ℝ)) :
    cost C κ K z t i n = 0 := by
  rw [cost,entry,cleared_zero P h _ _ hn,square,inner_zero_left,Complex.zero_re]

include P cover hz in
theorem thermal_iff (κ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    thermal C κ K z t ↔ weakNormalization C κ := by
  constructor
  · intro h
    apply (tests_iff (K:=K) P cover hz κ (heat_resolves J (show 0 ≤ t/2 by positivity))).mp
    intro p k j i ε hε N
    obtain ⟨n,hn,he⟩ := h (p,k,j,i) (ε^2) (sq_pos_of_pos hε) N
    rw [cost,square_eq J ht] at he
    refine ⟨n,hn,?_⟩
    exact lt_of_not_ge fun h' => (not_le.mpr he) (pow_le_pow_left₀ hε.le h' 2)
  · intro h i ε hε N
    obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop N).and
      (tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop (clearance (z i.2.2.2))))).exists
    refine ⟨n,hn,?_⟩
    rwa [cost_zero P h t i hn']

include P cover hz in
theorem witness (K : TensorBasis V) {κ t : ℝ} (ht : 0 ≤ t) (h : ¬weakNormalization C κ) :
    ∃ i : Test K, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ cost C κ K z t i n := by
  have hh : ¬thermal C κ K z t := mt (thermal_iff P cover hz κ ht).mp h
  unfold thermal at hh
  push_neg at hh
  obtain ⟨i,ε,hε,N,hN⟩ := hh
  exact ⟨i,ε,hε,eventually_atTop.2 ⟨N,hN⟩⟩

#print axioms XuGap.VacuumStress.Test
#print axioms XuGap.VacuumStress.numbering
#print axioms XuGap.VacuumStress.entry
#print axioms XuGap.VacuumStress.cost
#print axioms XuGap.VacuumStress.thermal
#print axioms XuGap.VacuumStress.cost_zero
#print axioms XuGap.VacuumStress.thermal_iff
#print axioms XuGap.VacuumStress.witness

end XuGap.VacuumStress
