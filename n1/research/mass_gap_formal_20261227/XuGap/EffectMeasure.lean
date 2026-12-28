import XuGap.EffectSpatial

/-!
# Uniform separation from the measured even algebra at twice the test radius
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {F G : Module.End ℂ D} {t : ℝ}
variable {R W Γ : H →L[ℂ] H}
variable [CompleteSpace H] {M : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {V A : H →L[ℂ] H} {Ω z v : H} {c : ℝ}

def ObservedColumn (R : ℝ) (b : ContDiffBump (0:ℝ)) (r : ℝ)
    (V : H →L[ℂ] H) (Ω : H) (A : H →L[ℂ] H) (z : H) : Prop :=
  ∃ M : StarSubalgebra ℂ (H →L[ℂ] H), EvenLocalBand R b 1 (2*r) V Ω M ∧
    ∀ x : H, SpatialValues M (V x) Ω (A x,z)

theorem observed_bound (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : ℝ) :
    ∃ (b : ContDiffBump (0:ℝ)) (C : ℝ), 4*1*b.rOut ≤ 1 ∧ 0 ≤ C ∧
    ∀ {r t : ℝ} {V A : H →L[ℂ] H} {Ω z : H}, 2*r ≤ 1 → 0 ≤ r → 0 < t →
      IsSelfAdjoint V → ‖V‖ ≤ 1 → V * V = V → ObservedColumn R b r V Ω A z →
      ‖V*A‖ ≤ t + (√(C*r) + ‖z‖/t) * ‖A‖ := by
  obtain ⟨b,C,hb,hc,h⟩ := small_ball (H := H) R
  refine ⟨b,2*C,hb,by positivity,?_⟩
  rintro r t V A Ω z hr hp ht hv hn hi ⟨M,k,s⟩
  refine (spatial_column s).estimate ?_ hv hn hi (by positivity) ht
  intro L hm hl
  exact (h k (by simpa using hr) _ hm hl).trans_eq (by ring)

theorem choose_separation {C B δ : ℝ} (hd : 0 < δ) :
    ∃ t r : ℝ, 0 < t ∧ 0 < r ∧ 2*r ≤ 1 ∧
      2 * (t + (t + √(C*r) * (B+t))) < δ := by
  let t := δ/8
  have ht : 0 < t := by unfold t; positivity
  have h : ContinuousAt (fun r : ℝ => 2 * (t + (t + √(C*r) * (B+t)))) 0 := by
    fun_prop
  have hk : 2 * (t + (t + √(C*0) * (B+t))) < δ := by
    simp only [mul_zero,Real.sqrt_zero,zero_mul,add_zero]
    unfold t
    linarith
  obtain ⟨r,hr,hb,he⟩ := (show ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < r ∧ r < 1/2 ∧ 2 * (t + (t + √(C*r) * (B+t))) < δ from by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
       (by norm_num : (0:ℝ) < 1/2)),mem_nhdsWithin_of_mem_nhds
       (h.eventually (gt_mem_nhds hk))] with r hp hu hh
    exact ⟨hp,hu,hh⟩).exists
  exact ⟨t,r,ht,hr,by linarith,he⟩

theorem lift_limit {ι H : Type*} [NormedAddCommGroup H] {l : Filter ι} {z : ι → H}
    {C B t r δ : ℝ} (hz : Tendsto z l (𝓝 0))
    (he : 2 * (t + (t + √(C*r) * (B+t))) < δ) :
    ∀ᶠ i in l, 2 * (t + (t + (√(C*r) + ‖z i‖/t) * (B+t))) < δ := by
  have a : ContinuousAt (fun u : H =>
      2 * (t + (t + (√(C*r) + ‖u‖/t) * (B+t)))) 0 := by fun_prop
  exact (a.tendsto.comp hz).eventually (gt_mem_nhds (by simpa using he))

#print axioms XuGap.observed_bound
#print axioms XuGap.choose_separation
#print axioms XuGap.lift_limit

end XuGap
