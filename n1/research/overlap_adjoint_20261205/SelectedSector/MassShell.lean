import XuGap.PauliRay
import XuGap.EnergySlab

/-! The invariant lower bound holds on every vector measure.
The resulting lower bound in a null direction is momentum dependent. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000



variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {d : ℝ}

theorem support_ae (S : JointSpectrum H) (x : H) :
    ∀ᵐ p ∂S.μ x, p ∈ jointSupport S.μ := by
  obtain ⟨b,hb,_,ht⟩ := TopologicalSpace.exists_countable_basis FourMomentum
  haveI := hb.to_subtype
  have h (i : b) : ∀ᵐ p ∂S.μ x, p ∈ i.val → S.μ x i.val ≠ 0 := by
    by_cases hi : S.μ x i.val = 0
    · have hh : ∀ᵐ p ∂S.μ x, p ∉ i.val := by
        rw [ae_iff]
        simpa only [not_not,setOf_mem_eq] using hi
      exact hh.mono fun _ hp hm => (hp hm).elim
    · exact Eventually.of_forall fun _ _ => hi
  filter_upwards [ae_all_iff.2 h] with p hp
  intro U hu hv
  obtain ⟨i,hi,hm,hs⟩ := ht.mem_nhds_iff.mp (hu.mem_nhds hv)
  exact ⟨x,fun he => hp ⟨i,hi⟩ hm (measure_mono_null hs he)⟩

theorem spin_space_norm (u : WeylPair) : ‖(splitPosition (spinRay u)).2‖ = spinRay u 0 := by
  have hn : 0 ≤ spinRay u 0 := by
    rw [spinRay_time]
    exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hs : ‖(splitPosition (spinRay u)).2‖^2 = (spinRay u 0)^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three,spinRay_null]
    simp only [Real.norm_eq_abs,sq_abs]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) hn).mp hs

theorem spin_lower (p : FourMomentum) (u : WeylPair) :
    spinRay u 0 * (p.1 - ‖p.2‖) ≤ ⟪jointVector p,spinRay u⟫_ℝ := by
  have h := neg_le_of_abs_le (abs_real_inner_le_norm (splitPosition (spinRay u)).2 p.2)
  rw [spin_space_norm] at h
  rw [real_inner_comm,jointVector_pair]
  change _ ≤ spinRay u 0 * p.1 + _
  linarith

theorem mass_quadratic {E r : ℝ} (hp : r ≤ E) (hr : 0 ≤ r)
    (h : d^2 ≤ E^2 - r^2) (t : ℝ) :
    2*t*d ≤ t^2*E + 2*(E-r) := by
  by_cases he : E = 0
  · subst E
    have hd : d = 0 := by nlinarith [sq_nonneg r,sq_nonneg d]
    rw [hd]
    linarith
  have h₁ : d^2 ≤ 2*E*(E-r) := by nlinarith [sq_nonneg (E-r)]
  apply (mul_le_mul_left (lt_of_le_of_ne (hr.trans hp) (Ne.symm he))).mp
  nlinarith only [sq_nonneg (t*E-d),h₁]

#print axioms XuGap.SelectedSector.support_ae
#print axioms XuGap.SelectedSector.spin_space_norm
#print axioms XuGap.SelectedSector.spin_lower
#print axioms XuGap.SelectedSector.mass_quadratic
end XuGap.SelectedSector
