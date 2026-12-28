import XuGap.MagneticIntegral
import XuGap.WardTransfer
import XuGap.SimpleRoot

/-!
# One lower bound for the root in every sector satisfying the ring law

The estimates use the same magnetic patch, profile normalizations
and bound on the partition function in all sectors.
-/
noncomputable section
open Filter Topology
namespace XuGap
variable {V W E Y D : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
open MeasureTheory
variable {α β : Type} {l : Filter α} {p : Filter β}
    {i : V →ₗ[ℂ] E} {q : V →ₗ[ℂ] W} {d : Y →ₗ[ℂ] E}
    {a : W →L[ℂ] D} {b : α → W →L[ℂ] D}
    {x : α → V} {m : α → β → E →ₗ[ℂ] ℂ} {P : β → ℂ} {ξ : ℂ} {C : ℝ}
variable {G ι : Type} [MeasurableSpace G] {μ : Measure G} [IsFiniteMeasure μ]
    {A : Set G} {c Z : ℝ} {v : ℂ}

theorem AuxiliaryRead.positive [l.NeBot] [p.NeBot] [FiniteDimensional ℂ W]
    {o : ι → W →L[ℂ] ℂ} {u : α → ι → W →L[ℂ] ℂ}
    (f : AuxiliaryRead l p i d x m P ξ C) (g : WardExact i q d)
    (sep : ∀ w, (∀ j, o j w = 0) → w = 0)
    (sm : ∀ w j, Tendsto (fun r => u r j w) l (𝓝 (o j w)))
    (small : ∀ j, Tendsto (fun r => u r j (q (x r))) l (𝓝 0))
    (a : MagneticIntegralPatch p μ A c Z P) :
    0 < ξ.re ∧ ξ.im = 0 ∧ μ.real A * c / Z ≤ ξ.re := by
  obtain ⟨s,j,h⟩ := fixed_witness_limit sep sm
  apply a.positive
  apply f.transfer g j h
  exact tendsto_pi_nhds.mpr fun k => small k

theorem magnetic_root_lower {γ : ℝ} (hc : 0 < γ) (h : γ ≤ ξ.re) (hv : v^2 = ξ) :
    v ≠ 0 ∧ Real.sqrt γ ≤ ‖v‖ := by
  have a := h.trans (Complex.re_le_norm ξ)
  rw [← hv,norm_pow] at a
  have b := (Real.sqrt_le_iff.mpr ⟨norm_nonneg v,a⟩)
  exact ⟨norm_pos_iff.mp ((Real.sqrt_pos.mpr hc).trans_le b),b⟩

theorem magnetic_root_inverse {γ : ℝ} (hc : 0 < γ) (h : γ ≤ ξ.re) (hv : v^2 = ξ)
    {t : ℝ} (ht : |t| ≤ 1) :
    (rootFactor v t)⁻¹ * rootFactor v t = 1 ∧
      ‖(rootFactor v t)⁻¹‖ ≤ (7/4 * Real.sqrt γ)⁻¹ := by
  obtain ⟨k,b⟩ := magnetic_root_lower hc h hv
  have a := root_inverse k ht
  refine ⟨a.2.1,a.2.2.trans ?_⟩
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left b (by norm_num))

#print axioms XuGap.AuxiliaryRead.positive
#print axioms XuGap.magnetic_root_lower
#print axioms XuGap.magnetic_root_inverse
end XuGap
