import Mathlib

namespace XuGap.MagneticSeparatedBumps947
open Set MeasureTheory

section Topology
variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Strict positivity persists on disjoint open rectangles with one
uniform positive lower bound. The actual smooth chart bumps may be
chosen inside these neighborhoods before any scale or cutoff choice. -/
theorem positive_disjoint_rectangles
    (K : X → X → ℝ) (hcont : Continuous (fun p : X×X => K p.1 p.2))
    (x y : X) (hxy : x ≠ y) (hpos : 0 < K x y) :
    ∃ (U V : Set X) (c : ℝ),
      IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V ∧
      0 < c ∧ ∀ u ∈ U, ∀ v ∈ V, c ≤ K u v := by
  let c := K x y / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hc' : c < K x y := by dsimp [c]; linarith
  have ho : IsOpen {p : X×X | c < K p.1 p.2} := isOpen_lt continuous_const hcont
  obtain ⟨U,V,hU,hV,hx,hy,hsub⟩ := isOpen_prod_iff.mp ho x y hc'
  obtain ⟨U',V',hU',hV',hx',hy',hdis⟩ := t2_separation hxy
  refine ⟨U∩U',V∩V',c,hU.inter hU',hV.inter hV',⟨hx,hx'⟩,⟨hy,hy'⟩,
    hdis.mono inter_subset_right inter_subset_right,hc,?_⟩
  intro u hu v hv
  have h := hsub (show (u,v) ∈ U ×ˢ V from ⟨hu.1,hv.1⟩)
  exact le_of_lt h

end Topology

section Weighted
variable {X : Type*} [MeasurableSpace X]

/-- Once smooth nonnegative f,g supported in those disjoint neighborhoods
are chosen, this proves a strictly positive weighted magnetic test.
All required integrability is explicitly present, and in the actual Gram
case follows from the finite separable smooth coordinate functions. -/
theorem weighted_kernel_positive
    (μ : Measure X) (K : X → X → ℝ) (f g : X → ℝ) (U V : Set X) (c : ℝ)
    (hc : 0 < c) (hK : ∀ x ∈ U, ∀ y ∈ V, c ≤ K x y)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y)
    (hfout : ∀ x, x ∉ U → f x = 0)
    (hgout : ∀ y, y ∉ V → g y = 0)
    (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hKi : ∀ x, Integrable (fun y => K x y * f x * g y) μ)
    (hKo : Integrable (fun x => ∫ y, K x y * f x * g y ∂μ) μ)
    (hfpos : 0 < ∫ x, f x ∂μ) (hgpos : 0 < ∫ y, g y ∂μ) :
    0 < ∫ x, (∫ y, K x y * f x * g y ∂μ) ∂μ := by
  have hpoint (x y : X) : c*f x*g y ≤ K x y*f x*g y := by
    by_cases hx : x ∈ U
    · by_cases hy : y ∈ V
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK x hx y hy) (hf x)) (hg y)
      · simp [hgout y hy]
    · simp [hfout x hx]
  have hinner (x : X) : (c*f x)*(∫ y, g y ∂μ) ≤ ∫ y, K x y*f x*g y ∂μ := by
    rw [←integral_const_mul]
    exact integral_mono (hgi.const_mul (c*f x)) (hKi x) (hpoint x)
  have hinner' (x : X) :
      (c*(∫ y, g y ∂μ))*f x ≤ ∫ y, K x y*f x*g y ∂μ := by
    calc
      _ = (c*f x)*(∫ y, g y ∂μ) := by ring
      _ ≤ _ := hinner x
  have houter := integral_mono (hfi.const_mul (c*(∫ y, g y ∂μ))) hKo hinner'
  rw [integral_const_mul] at houter
  exact lt_of_lt_of_le (mul_pos (mul_pos hc hgpos) hfpos) houter

end Weighted
end XuGap.MagneticSeparatedBumps947

#print axioms XuGap.MagneticSeparatedBumps947.positive_disjoint_rectangles
#print axioms XuGap.MagneticSeparatedBumps947.weighted_kernel_positive
