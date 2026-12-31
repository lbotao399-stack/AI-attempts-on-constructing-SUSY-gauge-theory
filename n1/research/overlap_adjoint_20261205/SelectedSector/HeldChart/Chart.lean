import HeldChart.Component

/-! Construct the Wick displacement on the original held set. A single factor of the link variation pays the comparison coupling. -/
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

def transport (bound : domain coord s u a g S) (h : Control K C)
    (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D) (hb : 0 ≤ B) (scale : t ≤ g*R)
    (p : ∀ᶠ x in 𝓝 u, ∀ j, speed K x t D (fun w => fundamental (U w j)))
    (q : ∀ᶠ x in 𝓝 u, ∀ j ∈ s, speed K x t B (fun w => a w j)) :
    Displacement S K u g R (rate K C D + B) where
  held := mask coord s
  offset := displacement coord u U a g
  center := centered coord s u U a bound
  smooth z i hi := (component coord s u U a h ht lt hd hb u p.self_of_nhds q.self_of_nhds z i hi).1
  measured i _ := offset_measured coord u U a i
  velocity := by
    filter_upwards [p,q] with x px qx z i hi k lo top
    have e := component coord s u U a h ht lt hd hb x px qx z i hi (g := g)
    have nn := nonnegative h hd
    rw [← mul_assoc]
    exact (e.2 k lo top).trans (mul_le_mul_of_nonneg_right scale (by positivity))

variable (bound : domain coord s u a g S) (h : Control K C)
    (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D) (hb : 0 ≤ B) (scale : t ≤ g*R)
    (p : ∀ᶠ x in 𝓝 u, ∀ j, speed K x t D (fun w => fundamental (U w j)))
    (q : ∀ᶠ x in 𝓝 u, ∀ j ∈ s, speed K x t B (fun w => a w j))

omit [Fintype J] in
theorem reads :
    (transport coord s u U a bound h ht lt hd hb scale p q).argument =
      argument coord s u U a g := by
  funext z w i
  change (if i ∈ mask coord s then displacement coord u U a g z i w / g else z.val i) = _
  split
  next hi => exact (held_read coord s u U a z w i hi).symm
  next hi =>
    obtain ⟨⟨j,k⟩,rfl⟩ := coord.surjective i
    have e : j ∉ s := by simpa only [mask_iff,Equiv.symm_apply_apply] using hi
    exact (congrFun (free_argument coord s u U a (g := g) z w j e) k).symm

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.transport
#print axioms XuGap.HeldChart.reads
