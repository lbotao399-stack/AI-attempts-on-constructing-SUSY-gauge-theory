import TargetFree.Kernel
import TargetFree.Average

/-! Smear every component with the very same pair of profiles. -/

namespace TargetFree
open Matrix
noncomputable section
open Paper TargetReconstruction MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap

theorem kernel_cont (σ : ℂ) (i j : Labels) (z : Pair) (hz : z.2 3 < z.1 3) :
    ContinuousAt (fun t => kernel σ t i j) z := by
  simp only [kernel,point,wick,bilinears_eq,strengths_eq]
  rcases i with i | i <;> rcases j with j | j
  · simp only [fromBlocks_apply₁₁,Matrix.smul_apply,smul_eq_mul,compound,of_apply]
    exact continuousAt_const.mul (((spin_cont σ _ _ z hz).mul (spin_cont σ _ _ z hz)).sub
      ((spin_cont σ _ _ z hz).mul (spin_cont σ _ _ z hz)))
  · exact continuousAt_const
  · exact continuousAt_const
  · simp only [fromBlocks_apply₂₂,Matrix.smul_apply,smul_eq_mul,kroneckerMap_apply]
    exact continuousAt_const.mul ((curl_cont _ _ _ z hz).mul (spin_cont σ _ _ z hz))

def smear (σ : ℂ) (f g : Test) : Matrix Labels Labels ℂ :=
  Matrix.of fun i j => average f g (fun t => kernel σ t i j)

theorem det_limit {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : ℕ → Matrix ι ι ℂ} {B : Matrix ι ι ℂ}
    (e : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (B i j))) :
    Tendsto (fun n => (A n).det) atTop (𝓝 B.det) := by
  simp only [Matrix.det_apply']
  exact tendsto_finsetSum _ fun σ _ => Tendsto.const_mul _
    (tendsto_finsetProd _ fun i _ => e (σ i) i)

theorem eventually_unit {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : ℕ → Matrix ι ι ℂ} {B : Matrix ι ι ℂ} (hb : IsUnit B)
    (e : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (B i j))) :
    ∀ᶠ n in atTop, IsUnit (A n) := by
  simp only [isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at hb ⊢
  exact (det_limit e).eventually_ne hb

theorem smoothed {σ : ℂ} (hs : σ ≠ 0)
    {x y : Space} (hxy : y 3 < x 3) {r : ℕ → ℝ} {f g : ℕ → Test}
    (hr : Tendsto r atTop (𝓝 0)) (hf : ∀ n, ProfileAt (r n) x (f n))
    (hg : ∀ n, ProfileAt (r n) y (g n)) :
    ∀ᶠ n in atTop, Separated (f n) (g n) ∧ IsUnit (smear σ (f n) (g n)) := by
  obtain ⟨d,hd,h⟩ := profile_room hxy
  refine (Filter.Eventually.mono (hr.eventually (ge_mem_nhds hd))
    (fun n a => h _ a _ _ (hf n) (hg n))).and ?_
  apply eventually_unit (kernel_unit hs (z := (x,y)) hxy)
  exact fun i j => average_limit hxy hr hf hg (kernel_cont σ i j)

theorem two_tests {σ : ℂ} (hs : σ ≠ 0) {x y : Space} (hxy : y 3 < x 3)
    {d : ℝ} (hd : 0 < d) :
    ∃ f g : Test, ProfileAt d x f ∧ ProfileAt d y g ∧ Separated f g ∧ IsUnit (smear σ f g) := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h : ∀ n, 0 < r n := fun n => by unfold r; positivity
  choose f hf using fun n => profile_exists x (h n)
  choose g hg using fun n => profile_exists y (h n)
  obtain ⟨n,⟨a,b⟩,c⟩ := ((smoothed hs hxy hr hf hg).and (hr.eventually (ge_mem_nhds hd))).exists
  exact ⟨f n,g n,⟨(hf n).1.trans (Metric.closedBall_subset_closedBall c),(hf n).2⟩,
    ⟨(hg n).1.trans (Metric.closedBall_subset_closedBall c),(hg n).2⟩,a,b⟩

end
end TargetFree

#print axioms TargetFree.kernel_cont
#print axioms TargetFree.smear
#print axioms TargetFree.det_limit
#print axioms TargetFree.eventually_unit
#print axioms TargetFree.smoothed
#print axioms TargetFree.two_tests
