import LapInterior

/-!
# Holomorphic charts on a common ball from continuous local Hankel data
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric
namespace LocalHankel
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem chart : ChartClaim := by
  intro H _ _ _ r f p h c
  obtain ⟨G,d,e⟩ := interior p h
  have real (x : ℝ) (a : |x| < 1/4) : G x = f (x * (r/2)) := by
    obtain ⟨w,m,l⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
    have ap (y : ℝ) (t : |y| < 1/4) : y*(r/2) ∈ Icc (-r) r := by
      obtain ⟨u,v⟩ := abs_lt.mp t
      constructor <;> nlinarith
    have j : (x:ℂ) ∈ ball (0:ℂ) (1/4) := by
      rwa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    have l' := (d.continuousOn.continuousAt (isOpen_ball.mem_nhds j)).tendsto.comp
      ((Complex.continuous_ofReal.tendsto _).comp l)
    have k := l.abs.eventually (gt_mem_nhds a)
    have q := (c _ (ap x a)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨l.mul_const (r/2),k.mono fun n t => ap _ t⟩)
    refine tendsto_nhds_unique (l'.congr' ?_) q
    filter_upwards [k] with n t
    obtain ⟨v,u⟩ := m n
    change G (w n) = f (w n * (r/2))
    rw [← u] at t ⊢
    exact e v t
  have k : 0 < r/2 := half_pos p
  refine ⟨fun z => G (z / ((r/2:ℝ):ℂ)), ?_, fun t a => ?_⟩
  · apply d.comp (differentiable_id.div_const _).differentiableOn
    intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball_zero_iff,norm_div,Complex.norm_of_nonneg k.le,div_lt_iff₀ k]
    change ‖z‖ < 1/4*(r/2)
    linarith
  · have q : |t/(r/2)| < 1/4 := by
      rw [abs_div,abs_of_pos k,div_lt_iff₀ k]
      linarith
    change G ((t:ℂ)/((r/2:ℝ):ℂ)) = _
    rw [← Complex.ofReal_div,real _ q,div_mul_cancel₀ _ k.ne']

#print axioms LocalHankel.chart
end LocalHankel
