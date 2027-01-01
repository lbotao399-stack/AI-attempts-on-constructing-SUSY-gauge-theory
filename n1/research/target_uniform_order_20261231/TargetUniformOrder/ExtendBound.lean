import TargetUniformOrder.Approximate
import TargetUniformOrder.Uniform

/-! A countable test bound passes first at each finite cutoff and then on the two tails. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {K : Set X} {e : ℕ → TestSpace X} {A : ArrayForm X}

theorem dense_bound (h : OnFamily K e) (ha : FiniteOrder A) (m n : ℕ)
    {B : ℝ} (hB : 0 ≤ B) {s : Orders} (he : ∀ i, ‖A m n (e i)‖ ≤ B * gauge s (e i)) :
    ∀ f ∈ testsOn K, ‖A m n f‖ ≤ B * gauge s f := by
  intro f hf
  obtain ⟨t,C,hC,hc⟩ := ha m n
  by_contra! hx
  let ε := (‖A m n f‖ - B * gauge s f)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hx)
  obtain ⟨i,hs,ht⟩ := neighbor h hf s t hB hC hε
  have h₁ := hc (f - e i)
  rw [map_sub] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (gauge_triangle s f (e i)) hB
  rw [mul_add] at h₂
  have h₃ := norm_le_norm_sub_add (A m n f) (A m n (e i))
  unfold ε at hs ht
  linarith [he i]

theorem ProbeBounds.common (hc : ProbeBounds A e) (h : OnFamily K e)
    (ha : FiniteOrder A) : CommonOrder A K := by
  obtain ⟨s,hs⟩ := hc.1
  refine ⟨s,?_⟩
  filter_upwards [hs] with m hm
  obtain ⟨B,hB,hb⟩ := hm
  exact ⟨B,hB,hb.mono fun n hn => dense_bound h ha m n hB hn⟩

theorem ProbeBounds.point (hc : ProbeBounds A e) (hK : IsClosed K)
    (h : OnFamily K e) (ha : FiniteOrder A) : PointBounds A K := by
  obtain ⟨s,hs⟩ := hc.common h ha
  obtain ⟨t,C,hC,ht⟩ := hc.2
  intro f hf
  refine ⟨C * gauge t f + 2,?_⟩
  filter_upwards [hs,ht] with m hm htm
  obtain ⟨B,hB,hb⟩ := hm
  obtain ⟨i,hi,hj⟩ := neighbor h hf s t hB hC zero_lt_one
  filter_upwards [hb,htm i] with n hn he
  have h₁ := hn (f-e i) (tsupport_sub_subset hK hf (h.1 i))
  rw [map_sub] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (gauge_triangle t f (e i)) hC
  rw [mul_add] at h₂
  linarith [norm_le_norm_sub_add (A m n f) (A m n (e i))]

theorem ProbeBounds.uniform [FiniteDimensional ℝ X] (hc : ProbeBounds A e)
    (hK : IsCompact K) (h : OnFamily K e) (ha : FiniteOrder A) : UniformBound A K :=
  UniformOrder.uniform hK (hc.point hK.isClosed h ha) (hc.common h ha)

end
end TargetReconstruction.UniformOrder
