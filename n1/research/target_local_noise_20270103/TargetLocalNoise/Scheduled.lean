import TargetLocalNoise.Rows
import TargetLocalNoise.Uniform

/-! The short-scalar delay with the actual buffer, shift and width. No logarithm of the lattice volume enters unless it enters a supplied local roster. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
open TargetLocalWard Paper
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {N : ℕ+} {ρ : Chart N} {P : Set (Edge N)} {f : GaugeField N → ℂ}
variable {M r s a : ℝ} {T : E →L[ℝ] Frame N}
variable {A : Ω → E → Frame N} {Q : Ω → E → ℂ} {B K : Ω → ℝ}
open Metric
variable {V : Ω → ℝ}
variable {I : Type*} [Fintype I] [Nonempty I] {G : I → Ω → ℝ}
variable {p q : ℕ} {m v R D : ℝ} [IsProbabilityMeasure μ]
variable [FiniteDimensional ℝ E]
theorem scheduled {x L C b R₀ D₀ : ℝ} {j h e d : ℕ}
    (hL : 1 ≤ L) (hx : 1 ≤ x) (hw : waiting (jointPower p q j h e) d ≤ x)
    (hc : 0 ≤ C) (hc' : C ≤ L) (ht : ‖T‖ ≤ C/L) (hm : 0 ≤ M)
    (hlaw : LocalLaw ρ P f T (C/L) (C/L^2) a) (ha : a ≤ errorAt (nextScale x L))
    (hp : ∀ᵐ w ∂μ, Data ρ f T M (C/L) a A Q B V K w)
    (hb : Integrable B μ) (hv : AEMeasurable V μ) (hk : AEMeasurable K μ)
    (eb : (∫ w, B w ∂μ) ≤ b)
    (g : Marginals μ G m v) (hm' : 0 ≤ m) (hv' : 0 ≤ v)
    (hr : 0 ≤ R) (hd : 0 ≤ D) (hg : ∀ᵐ w ∂μ, Growth G p q R D B V K w)
    (hu : 0 ≤ R₀) (hk' : 0 ≤ D₀)
    (he : Real.log (2*(Fintype.card I:ℝ)) ≤ ((1+(buffer x:ℝ))^j)^2)
    (hs : R ≤ R₀*(1+(buffer x:ℝ))^h) (hD : D ≤ D₀*(1+(buffer x:ℝ))^e)
    {S : Set E} (hz : ball 0 1 ⊆ closure S)
    (hi : ∀ z ∈ S, AEStronglyMeasurable (fun w => readout ρ f A Q w z) μ) :
    Six μ ρ f A Q (priceAt C L (4*M) b
      (remainder p q d m v R₀ D₀ (nextScale x L) (jointPower p q j h e)) 1) := by
  apply (gaussian_bound hlaw hL hc hc' ht hm hp hb hv hk eb g hm' hv' hr hd hg hz hi).mono
  have hy := next_ge x hL
  obtain ⟨hy',he',hn⟩ := ready (hw.trans hy)
  have hJ := late (p:=p) (q:=q) hx hy hy' he' hn hm' hv' hr hd ha hu hk' he hs hD
  unfold priceAt
  rw [mul_one,mul_assoc 5048]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hJ (by norm_num))) (by positivity)

end
end TargetLocalNoise

#print axioms TargetLocalNoise.scheduled
