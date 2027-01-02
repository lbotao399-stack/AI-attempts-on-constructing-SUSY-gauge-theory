import HeldChart.Compact

/-! The log and the true chart density have uniform bounds from derivatives of the copied link in its original matrix norm. The fixed left factor includes the held link itself. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {x : E} {t D C : ℝ}

open WickJets

structure Control (K : ℕ) (C : ℝ) : Prop where
  large : 1 ≤ C
  log : ∀ V U : SU2, ∀ i ≤ K,
    ‖iteratedFDeriv ℝ i read (fundamental V, fundamental U)‖ ≤ C
  jac : ∀ V U : SU2, ∀ i ≤ K,
    ‖iteratedFDeriv ℝ i (density ∘ read) (fundamental V, fundamental U)‖ ≤ C

theorem control (K : ℕ) : ∃ C : ℝ, Control K C := by
  obtain ⟨A,hA,h⟩ := fixed_pair read_smooth K
  obtain ⟨B,_,h'⟩ := fixed_pair (smooth_density.comp read_smooth) K
  exact ⟨max A B,hA.trans (le_max_left _ _),fun V U i e => (h V U i e).trans (le_max_left _ _),
    fun V U i e => (h' V U i e).trans (le_max_right _ _)⟩

def rate (K : ℕ) (C D : ℝ) := (2+(K.factorial:ℝ)*C)*D

variable {U : E → SU2} (h : Control K C)
    (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)
    (p : speed K x t D (fun w => fundamental (U w)))

include h hd in
theorem nonnegative : 0 ≤ rate K C D := by
  have e := zero_le_one.trans h.large
  unfold rate
  positivity

include h ht lt hd p in
theorem offset_rate (V : SU2) :
    speed K x t (rate K C D) (fun w => logarithm (fundamental (V * (U w)⁻¹))) := by
  have l := (p.pair (fundamental V)).post ht lt hd
    (read_smooth.of_le (m := K) (WithTop.coe_le_coe.mpr (show (K:ℕ∞) ≤ ⊤ from le_top))) (zero_le_one.trans h.large) (h.log V (U x))
  simpa only [Function.comp_def,read_actual,rate] using l

include h ht lt hd p in
theorem haar_rate (V : SU2) :
    priced K x (rate K C D) C (fun w => density (logarithm (fundamental (V * (U w)⁻¹)))) := by
  have l := (p.pair (fundamental V)).post ht lt hd
    ((smooth_density.comp read_smooth).of_le (m := K) (WithTop.coe_le_coe.mpr (show (K:ℕ∞) ≤ ⊤ from le_top))) (zero_le_one.trans h.large)
    (h.jac V (U x))
  have v : speed K x t (rate K C D) (fun w => density (logarithm (fundamental (V * (U w)⁻¹)))) := by
    simpa only [Function.comp_def,read_actual,rate] using l
  refine ⟨v.1,fun k hk => ?_⟩
  by_cases e : k = 0
  · subst k
    simpa only [norm_iteratedFDeriv_zero,Function.comp_apply,read_actual,pow_zero,one_mul]
      using h.jac V (U x) 0 (Nat.zero_le K)
  rw [mul_comm]
  exact (v.2 k (by omega) hk).trans (mul_le_mul_of_nonneg_right (lt.trans h.large)
    (pow_nonneg (nonnegative h hd) _))

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.Control
#print axioms XuGap.HeldChart.control
#print axioms XuGap.HeldChart.rate
#print axioms XuGap.HeldChart.nonnegative
#print axioms XuGap.HeldChart.offset_rate
#print axioms XuGap.HeldChart.haar_rate
