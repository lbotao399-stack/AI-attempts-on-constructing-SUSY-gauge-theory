import MeridianLinear

/-! # From a single directional derivative to bounded averages -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


open Metric

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {a : ℝ → Momentum → G} {q : ℝ → ℂ} {w : Momentum}
    {R₀ : Module.Dual ℂ G}

/-- L and M are fixed angular tests. Only the original separated product
has a transport law. No differentiated bound on its approximation is used. -/
def meridian_transport (a : ℝ → Momentum → G) (q : ℝ → ℂ)
    (B₀ : Module.Dual ℂ (Momentum → G)) : Prop :=
  ∃ (L M : ℝ → Module.Dual ℂ (sphere_tests G)) (c : ℝ),
    (∀ x, ContinuousOn (fun s => L s x) (Icc 0 1)) ∧
    (∀ x, ContinuousOn (fun s => M s x) (Icc 0 1)) ∧
    (∀ x, L 0 x = B₀ x.val) ∧
    ∀ᶠ t in atTop, ∃ F D : ℝ → ℂ,
      F 0 = q t ∧ ContinuousOn F (Icc 0 1) ∧ IntervalIntegrable D volume 0 1 ∧
      (∀ s ∈ Ioo 0 1, HasDerivAt F (D s) s) ∧
      ∀ (x : sphere_tests G) (r : Momentum → ℝ), Integrable r direction_law →
      (∀ᵐ u ∂direction_law, 0 ≤ r u ∧ (u ∈ upper_cap → ‖a t u - x.val u‖ ≤ r u)) →
      (∫ s in (0:ℝ)..1, (‖F s - L s x‖ + ‖D s - M s x‖)) ≤ c * ∫ u, r u ∂direction_law

theorem meridian_means {B₀ : Module.Dual ℂ (Momentum → G)}
    (h : meridian_transport a q B₀) : angular_means a q B₀ := by
  obtain ⟨L,M,c,hL,hM,e,p⟩ := h
  let b := fun n : ℕ => 1 / ((n:ℝ)+1)
  choose f hf using fun n : ℕ =>
    meridian_functional (sphere_tests G) L M hL hM (meridian_lengths.2 n)
  refine ⟨f,?_,?_⟩
  · intro g hg
    let x : sphere_tests G := ⟨g,hg⟩
    have eq : B₀ g = L 0 x := (e x).symm
    rw [eq]
    exact ((meridian_limit (hL x) (hM x)).comp meridian_lengths.1).congr'
      (Eventually.of_forall fun n => (hf n x).symm)
  intro n
  have hb : b n ∈ Ioc 0 1 := meridian_lengths.2 n
  refine ⟨(b n)⁻¹*c,?_⟩
  filter_upwards [p] with t ht
  obtain ⟨F,D,ini,hF,hD,d,bd⟩ := ht
  intro g hg r hr hrg
  let x : sphere_tests G := ⟨g,hg⟩
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) hb.2
  have sm : uIcc 0 (b n) ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hb.1.le,uIcc_of_le zero_le_one]
    exact sub
  have iden := meridian_identity hb.1 (hF.mono sub) (hD.mono_set sm)
    (fun s hs => d s ⟨hs.1,hs.2.trans_le hb.2⟩)
  have i₁ := hF.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have i₂ := (hL x).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have i₃ := (hM x).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [← ini,← iden,show f n g = _ from hf n x,mul_assoc]
  refine (meridian_difference hb.1 hb.2 (i₁.mono_set sm) (hD.mono_set sm)
    (i₂.mono_set sm) (i₃.mono_set sm)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hb.1.le)
  apply le_trans _ (bd x r hr hrg)
  exact intervalIntegral.integral_mono_interval le_rfl hb.1.le hb.2
    (Eventually.of_forall fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
    ((i₁.sub i₂).norm.add (hD.sub i₃).norm)

#print axioms XuGap.EnergyUnits.meridian_means

end EnergyUnits
end XuGap
