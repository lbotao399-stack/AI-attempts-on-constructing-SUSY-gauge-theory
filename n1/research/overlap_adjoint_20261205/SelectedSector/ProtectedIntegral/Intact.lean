import ProtectedIntegral.Roster

/-! The extension is exact under the intact chart product. An outer hold cutoff is one on a neighborhood of every contributing displacement, including transition regions. -/
namespace XuGap.ProtectedIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open MovingIntegral (Input)
open Filter Topology
variable {J Λ : Type} {s : Finset J} (p : Plan s Λ)

variable [Fintype Λ] {c d t : ℝ} {b : Coefficient p} {U : Input s}
    {v : J → Fin 3 → ℝ} (ht : 0 < t)

def chart (s : Finset J) (c t : ℝ) (v : J → Fin 3 → ℝ) :=
  ∏ j ∈ s, cutoff c t (v j)

include ht in
theorem intact (hc : 0 < c) (wide : ∀ i, 2*c < p.width i) :
    chart s c t v * assemble p t b U v =
      chart s c t v * ∏ i, apply (p.kind i) (sample p b i U) 1 := by
  by_cases q : chart s c t v = 0
  · rw [q,zero_mul,zero_mul]
  apply congrArg (chart s c t v * ·)
  apply Finset.prod_congr rfl
  intro i _
  apply congrArg (apply (p.kind i) (sample p b i U))
  apply Finset.prod_eq_one
  intro j hj
  have ne : cutoff c t (v j) ≠ 0 := fun e => q (Finset.prod_eq_zero (p.sub i hj) e)
  exact (nesting hc ht (wide i) (subset_tsupport _ ne)).self_of_nhds

include ht in
theorem hold (wide : ∀ i, 2*p.width i < d) (ne : assemble p t b U v ≠ 0) :
    ∀ᶠ w in 𝓝 v, chart s d t w = 1 := by
  have e : ∀ᶠ w in 𝓝 v, ∀ j ∈ s, cutoff d t (w j) = 1 := by
    refine (eventually_all_finite s.finite_toSet).mpr ?_
    intro j hj
    obtain ⟨i,hi⟩ := p.cover j hj
    have q : cutoff (p.width i) t (v j) ≠ 0 := by
      intro z
      apply ne
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [show shield p t i v = 0 from Finset.prod_eq_zero hi z]
      exact (apply_zero _ _).1
    exact ((continuous_apply j).tendsto v).eventually
      (nesting (p.positive i) ht (wide i) (subset_tsupport _ q))
  exact e.mono fun _ h => Finset.prod_eq_one h

include ht in
theorem insert_hold (wide : ∀ i, 2*p.width i < d) :
    chart s d t v * assemble p t b U v = assemble p t b U v := by
  by_cases q : assemble p t b U v = 0
  · rw [q,mul_zero]
  rw [(hold p ht wide q).self_of_nhds,one_mul]

theorem delay (d : ℝ) (hd : 0 < d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 2*d*t ≤ HeldChart.radius := by
  have e : 0 < HeldChart.radius/(2*d) := div_pos HeldChart.radius_pos (by positivity)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds e)] with t h
  rw [mul_comm]
  exact ((lt_div_iff₀ (by positivity : 0 < 2*d)).mp h).le

end
end XuGap.ProtectedIntegral
#print axioms XuGap.ProtectedIntegral.chart
#print axioms XuGap.ProtectedIntegral.intact
#print axioms XuGap.ProtectedIntegral.hold
#print axioms XuGap.ProtectedIntegral.insert_hold
#print axioms XuGap.ProtectedIntegral.delay
