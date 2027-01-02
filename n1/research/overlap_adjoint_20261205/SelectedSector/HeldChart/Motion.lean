import HeldChart.Chart
import HeldChart.Density

/-! Supply the displacement and the full chart part of the moving marginal. The covariance is still an independent input. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set

open WickJets
variable {J ι E : Type} [Fintype J] [Fintype ι] [DecidableEq J] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coord : J × Fin 3 ≃ ι) (s : Finset J) (u : E) (U : E → J → SU2)
    (a : E → J → Fin 3 → ℝ) {g : ℝ} {S : Set (ι → ℝ)}
    {K : ℕ} {t D B C R : ℝ}

variable (bound : domain coord s u a g S) (h : Control K C)
    (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D) (hb : 0 ≤ B) (scale : t ≤ g*R)
    (p : ∀ᶠ x in 𝓝 u, ∀ j, speed K x t D (fun w => fundamental (U w j)))
    (q : ∀ᶠ x in 𝓝 u, ∀ j ∈ s, speed K x t B (fun w => a w j))

variable {A : E → Matrix ι ι ℝ} {β : ℂ} {D₀ B₀ : ℝ}
    (pos : ∀ w, (A w).PosDef) (re : 0 < β.re)
    (hg : 0 < g) (hr : 0 ≤ R) (d₀ : 0 ≤ D₀) (b₀ : 0 ≤ B₀)
    (data : ∀ᶠ w in 𝓝 u,
      (∀ i l, priced K w D₀ B₀ (fun x => A x i l)) ∧ (∀ i l, ‖(A w)⁻¹ i l‖ ≤ B₀))

omit [Fintype J] [DecidableEq J] in
include pos re hg hr d₀ b₀ data in
theorem motion :
    KernelJets.Motion K u A β (transport coord s u U a bound h ht lt hd hb scale p q).argument
      (haar coord s u U a g) g D₀ B₀ R (rate K C D + B) (density 0/2) (rate K C D) C := by
  have dr := nonnegative h hd
  have m := add_nonneg dr hb
  let Z := transport coord s u U a bound h ht lt hd hb scale p q
  refine ⟨pos,re,hg,d₀,b₀,hr,m,half_pos (density_pos _),dr,zero_le_one.trans h.large,
    Z.original hg,Z.diff,Z.measurable,fun _ _ _ => density_pos _,
    haar_measured coord s u U a,data,Z.control hg hr m,?_⟩
  filter_upwards [p] with x px z i
  exact density_bound coord s u U a h ht lt hd x px z i

omit [Fintype J] in
include pos re hg hr d₀ b₀ data h ht lt hd hb scale p q bound in
theorem physical_motion :
    KernelJets.Motion K u A β (argument coord s u U a g (S := S))
      (haar coord s u U a g) g D₀ B₀ R (rate K C D + B) (density 0/2) (rate K C D) C := by
  rw [← reads coord s u U a bound h ht lt hd hb scale p q]
  exact motion coord s u U a bound h ht lt hd hb scale p q pos re hg hr d₀ b₀ data

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.motion
#print axioms XuGap.HeldChart.physical_motion
