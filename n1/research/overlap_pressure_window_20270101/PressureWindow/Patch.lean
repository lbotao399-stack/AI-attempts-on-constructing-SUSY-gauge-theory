import SelectedVacua.Trajectory

/-! Residual masses on a selected rectangle. In the extension argument of SourcedLimits.FaeFill the values off the grid are zero. Here we keep every original mass there. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace PressureWindow

open LatticeDag LatticeDag.BoundsSplit LatticeDag.Energy SelectedVacua
variable {t v : Trajectory} {p c : ℕ → ℕ} {hp : StrictMono p} {hc : StrictMono c}

def patch (t v : Trajectory) (p c : ℕ → ℕ) : ℕ → ℕ → ℝ :=
  extend p (fun i => extend c (v.m i) (t.m (p i))) t.m

theorem patch_at (hp : StrictMono p) (hc : StrictMono c) (t v : Trajectory) (i N : ℕ) :
    patch t v p c (p i) (c N) = v.m i N := by
  rw [patch,hp.injective.extend_apply,hc.injective.extend_apply]

theorem patch_off (hp : StrictMono p) (t v : Trajectory)
    {i N : ℕ} (h : ¬(i ∈ range p ∧ N ∈ range c)) :
    patch t v p c i N = t.m i N := by
  by_cases b : i ∈ range p
  · obtain ⟨j,rfl⟩ := b
    have ne : N ∉ range c := fun g => h ⟨mem_range_self _,g⟩
    rw [patch,hp.injective.extend_apply,extend_apply' _ _ _ ne]
  rw [patch,extend_apply' _ _ _ b]

theorem patch_nn (hp : StrictMono p) (hc : StrictMono c) (t v : Trajectory)
    (i N : ℕ) : 0 ≤ patch t v p c i N := by
  by_cases b : i ∈ range p ∧ N ∈ range c
  · obtain ⟨⟨j,rfl⟩,k,rfl⟩ := b
    rw [patch_at hp hc]
    exact v.m_nonneg _ _
  rw [patch_off hp _ _ b]
  exact t.m_nonneg _ _

theorem patch_lim (e : massless v = massless (t.sub p c hp hc)) (i K : ℕ) :
    Tendsto (fun N => patch t v p c i N / t.a N * t.β i N ^ K) atTop (𝓝 0) := by
  have g (j : ℕ) : Tendsto (fun N => v.m j N / t.a (c N) * t.β (p j) (c N) ^ K)
      atTop (𝓝 0) := by
    change Tendsto (fun N => v.m j N / (massless (t.sub p c hp hc)).a N *
      (massless (t.sub p c hp hc)).β j N ^ K) atTop (𝓝 0)
    rw [← e]
    exact v.m_lim j K
  by_cases b : i ∈ range p
  · obtain ⟨j,rfl⟩ := b
    rw [tendsto_def]
    intro U hU
    obtain ⟨k,hk⟩ := eventually_atTop.mp ((g j).eventually hU)
    filter_upwards [eventually_ge_atTop (c k), (t.m_lim (p j) K).eventually hU] with N hN w
    by_cases a : N ∈ range c
    · obtain ⟨m,rfl⟩ := a
      simp only [mem_preimage,patch_at hp hc]
      exact hk m (hc.le_iff_le.mp hN)
    simpa only [mem_preimage,patch_off hp t v (show ¬(p j ∈ range p ∧ N ∈ range c) from
      fun z => a z.2)] using w
  exact (t.m_lim i K).congr fun _ => by rw [patch_off hp t v (fun z => b z.1)]

end PressureWindow

#print axioms PressureWindow.patch_at
#print axioms PressureWindow.patch_off
#print axioms PressureWindow.patch_nn
#print axioms PressureWindow.patch_lim
