import HeldChart.Protected

/-! Restrict both endpoints separately to the injective neighborhood. No bound on the translating link is needed. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set
open scoped ENNReal

def admissible (x : Fin 3 → ℝ) :=
  logarithm (fundamental (link x)) = x ∧ regular (link x) ∧ jac x = volumeFactor x

theorem admissible_near : ∀ᶠ x in 𝓝 0, admissible x := by
  have c : Tendsto link (𝓝 0) (𝓝 1) := by simpa only [link_zero] using continuous_link.tendsto 0
  exact log_link.and ((c.eventually near_one).and jac_agrees)

variable {s t : Set (Fin 3 → ℝ)}
    (p : ∀ x ∈ s, admissible x) (q : ∀ y ∈ t, admissible y)

include p in
theorem one_to_one : InjOn link s := by
  intro x hx y hy e
  rw [← (p x hx).1,e,(p y hy).1]

include p in
theorem image_measurable (hs : MeasurableSet s) : MeasurableSet (link '' s) :=
  hs.image_of_continuousOn_injOn continuous_link.continuousOn (one_to_one p)

def region (s t : Set (Fin 3 → ℝ)) (V : SU2) :=
  (fun x => link x * V) ⁻¹' (link '' t) ∩ s

include q in
theorem region_measurable (hs : MeasurableSet s) (ht : MeasurableSet t) (V : SU2) :
    MeasurableSet (region s t V) :=
  ((image_measurable q ht).preimage
    (continuous_link.mul (continuous_const (y := V))).measurable).inter hs

include p q in
theorem at_pair {x : Fin 3 → ℝ} {V : SU2} (hx : x ∈ region s t V) :
    protectedPair x V ∧ translation V x ∈ t := by
  obtain ⟨⟨y,hy,e⟩,h⟩ := hx
  change link y = link x * V at e
  have a : translation V x = y := by rw [translation,← e,(q y hy).1]
  exact ⟨⟨(p x h).1,e ▸ (q y hy).2.1,(p x h).2.2,a.symm ▸ (q y hy).2.2⟩,a.symm ▸ hy⟩

include p q in
theorem swap_image (V : SU2) :
    translation V '' region s t V = region t s V⁻¹ := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,b⟩ := at_pair p q hx
    exact ⟨⟨x,hx.2,by
      change link x = link (translation V x) * V⁻¹
      rw [(held_near a.2.1).self_of_nhds,mul_inv_cancel_right]⟩,b⟩
  intro hy
  obtain ⟨⟨x,hx,e⟩,h⟩ := hy
  change link x = link y * V⁻¹ at e
  have eq : link x * V = link y := by rw [e,inv_mul_cancel_right]
  exact ⟨x,⟨⟨y,h,eq.symm⟩,hx⟩,by rw [translation,eq,(q y h).1]⟩

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.admissible
#print axioms XuGap.HeldChart.admissible_near
#print axioms XuGap.HeldChart.one_to_one
#print axioms XuGap.HeldChart.image_measurable
#print axioms XuGap.HeldChart.region
#print axioms XuGap.HeldChart.region_measurable
#print axioms XuGap.HeldChart.at_pair
#print axioms XuGap.HeldChart.swap_image
