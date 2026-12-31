import TargetUniformOrder.ExtendBound

/-! Extend joint cutoff Cauchy estimates and successive error bounds from a countable family. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {K : Set X} {e : ℕ → TestSpace X} {A : ArrayForm X}

theorem at_pair {m n : ℕ} {s : Orders} {B : ℝ}
    (hK : IsClosed K) (hb : ∀ f ∈ testsOn K, ‖A m n f‖ ≤ B * gauge s f)
    {f g : TestSpace X} (hf : f ∈ testsOn K) (hg : g ∈ testsOn K) :
    dist (A m n f) (A m n g) ≤ B * gauge s (f - g) := by
  rw [dist_eq_norm,← map_sub]
  exact hb _ (tsupport_sub_subset hK hf hg)

theorem fill_inner {m : ℕ} {s : Orders} (hK : IsClosed K) (he : OnFamily K e)
    (h : FixedPeriod A K s m) (hc : ∀ i, CauchySeq (fun n => A m n (e i)))
    (f : TestSpace X) (hf : f ∈ testsOn K) :
    CauchySeq (fun n => A m n f) := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨p,hp⟩ := eventually_atTop.mp h
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have hd : 0 < ε/3 := by positivity
  obtain ⟨i,hi,_⟩ := neighbor he hf s s hB hB hd
  obtain ⟨q,hq⟩ := Metric.cauchySeq_iff.mp (hc i) _ hd
  refine ⟨max p q,fun n hn r hr => ?_⟩
  have h₁ := (at_pair hK (hp n ((le_max_left _ _).trans hn)) hf (he.1 i)).trans_lt hi
  have h₂ := (at_pair hK (hp r ((le_max_left _ _).trans hr)) hf (he.1 i)).trans_lt hi
  have h₃ := hq n ((le_max_right _ _).trans hn) r ((le_max_right _ _).trans hr)
  apply lt_of_le_of_lt (dist_triangle4_right _ _ (A m n (e i)) (A m r (e i)))
  linarith

theorem fill_outer {z : TestSpace X → ℂ} {C : ℝ} {t : Orders}
    (hK : IsClosed K) (he : OnFamily K e) (h : UniformBound A K) (hC : 0 ≤ C)
    (hz : ∀ f ∈ testsOn K, ∀ g ∈ testsOn K, ‖z f - z g‖ ≤ C * gauge t (f - g))
    (hc : ∀ i, Close A (e i) (z (e i))) (f : TestSpace X) (hf : f ∈ testsOn K) :
    Close A f (z f) := by
  intro ε hε
  obtain ⟨B,s,h⟩ := h
  have hd : 0 < ε/3 := by positivity
  obtain ⟨i,hi,hj⟩ := neighbor he hf s t (le_max_right B 0) hC hd
  filter_upwards [h,hc i _ hd] with m hm he'
  filter_upwards [hm,he'] with n hn hn'
  have h₁ := lt_of_le_of_lt ((at_pair hK hn hf (he.1 i)).trans
    (mul_le_mul_of_nonneg_right (le_max_left B 0) (apply_nonneg _ _))) hi
  have h₂ := (hz f hf _ (he.1 i)).trans_lt hj
  rw [← dist_eq_norm] at h₂ hn' ⊢
  apply lt_of_le_of_lt (dist_triangle4_right _ _ (A m n (e i)) (z (e i)))
  linarith

end
end TargetReconstruction.UniformOrder
