import D4Bridge.MinorityTest

/-! Only a cofinal lower bound on the common part is needed. A short-distance limit upgrades the cofinal lower bound to an eventual one. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {I : Type*} {s : Filter I} {R J : I → ℝ} {x v : ℝ}

theorem shared_limit_bound (t : Tendsto R s (𝓝 (x*v)))
    (q : ∀ᶠ i in s, R i ≤ J i ∧ J i ≤ 2 * R i)
    {r : ℝ} (p : ∃ᶠ i in s, r ≤ J i) :
    r ≤ 2 * x * v := by
  by_contra! lt
  have e : x * v < r / 2 := by linarith
  obtain ⟨i, l, ⟨_,u⟩,d⟩ := (p.and_eventually (q.and (t.eventually (gt_mem_nhds e)))).exists
  change R i < r / 2 at d
  linarith

theorem shared_limit_iff [s.NeBot] (t : Tendsto R s (𝓝 (x*v))) (hv : 0 < v)
    (q : ∀ᶠ i in s, R i ≤ J i ∧ J i ≤ 2 * R i) :
    (0 < x ↔ ∃ r : ℝ, 0 < r ∧ ∃ᶠ i in s, r ≤ J i) ∧
    (0 < x ↔ ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in s, r ≤ J i) := by
  have a (p : 0 < x) : ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in s, r ≤ J i := by
    obtain ⟨r,hr,lo⟩ := exists_between (mul_pos p hv)
    refine ⟨r,hr,?_⟩
    filter_upwards [q, t.eventually (lt_mem_nhds lo)] with i h l
    exact (show r < R i from l).le.trans h.1
  have b (p : ∃ r : ℝ, 0 < r ∧ ∃ᶠ i in s, r ≤ J i) : 0 < x := by
    obtain ⟨r,hr,hi⟩ := p
    have p := hr.trans_le (shared_limit_bound t q hi)
    exact pos_of_mul_pos_right (pos_of_mul_pos_left p hv.le) (by norm_num)
  exact ⟨⟨fun p => (a p).imp fun _ h => ⟨h.1,h.2.frequently⟩,b⟩,
    ⟨a,fun p => b (p.imp fun _ h => ⟨h.1,h.2.frequently⟩)⟩⟩

#print axioms XuGap.NativeSchwartz.shared_limit_bound
#print axioms XuGap.NativeSchwartz.shared_limit_iff
end XuGap.NativeSchwartz
