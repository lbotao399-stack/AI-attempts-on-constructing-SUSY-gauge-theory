import EdgeDisk

/-! # Joint and iterated limits without a boundary convergence rate -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric
variable {E : Type} [NormedAddCommGroup E]
    {f g : ℂ → E} {z : ℂ} {r : ℝ}

variable {α : Type} {p : Filter α} {u : E}

theorem edge_joint_zero {F : α → ℂ → E} {G : ℕ → ℂ → E}
    (hr : 0 < r) (h0 : Tendsto (fun j => G j 0) atTop (𝓝 u))
    (hc : ∀ᶠ j in atTop, ContinuousAt (G j) 0)
    (hh : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in p ×ˢ (atTop : Filter ℕ),
      ∀ a : ℝ, |a| ≤ r → ‖F i.1 a - G i.2 a‖ ≤ ε)
    {a : α → ℝ} (ha : Tendsto a p (𝓝 0)) :
    Tendsto (fun i => F i (a i)) p (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨U,hu,V,hv,h⟩ := eventually_prod_iff.mp (hh _ he)
  obtain ⟨j,hj,hc',h0'⟩ := (hv.and (hc.and (Metric.tendsto_nhds.mp h0 _ he))).exists
  have h1 : Tendsto (fun i => (a i:ℂ)) p (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).comp ha
  have h2 := hc'.tendsto.comp h1
  have h3 : Tendsto (fun i => |a i|) p (𝓝 0) := by simpa using ha.abs
  filter_upwards [hu, h3.eventually (ge_mem_nhds hr), Metric.tendsto_nhds.mp h2 _ he]
    with i hi hai ht
  have hb : dist (F i (a i)) (G j (a i)) ≤ ε/3 := by
    rw [dist_eq_norm]
    exact h hi hj _ hai
  change dist (G j (a i)) (G j 0) < ε/3 at ht
  exact (dist_triangle _ (G j (a i)) _).trans_lt
    (by linarith [dist_triangle (G j (a i)) (G j 0) u])

theorem edge_remove_inner {F : α → ℕ → E} {f : α → E}
    (h : Tendsto (fun i : α × ℕ => F i.1 i.2) (p ×ˢ atTop) (𝓝 u))
    (hi : ∀ᶠ x in p, Tendsto (F x) atTop (𝓝 (f x))) : Tendsto f p (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨U,hU,V,hV,hw⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp h _ (half_pos hε))
  filter_upwards [hU, hi] with x hx hk
  have hb : dist (f x) u ≤ ε/2 :=
    le_of_tendsto (hk.dist tendsto_const_nhds) (hV.mono fun j hj => (hw hx hj).le)
  exact hb.trans_lt (half_lt_self hε)

theorem edge_diagonal {F : ℕ → E} {A : ℕ → ℕ → E} {B : ℕ → E} {c : ℝ}
    (he : ∀ᶠ i in atTop, ∀ j, ‖F j - A i j‖ ≤ c / (i:ℝ))
    (ha : ∀ᶠ i in atTop, Tendsto (A i) atTop (𝓝 (B i)))
    (hb : Tendsto B atTop (𝓝 u)) : Tendsto F atTop (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ := show 0 < ε/3 by positivity
  have ht := (tendsto_const_nhds (x := c)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨i,hi,hk,h1,h2⟩ := (he.and (ha.and ((ht.eventually (gt_mem_nhds hδ)).and
    (Metric.tendsto_nhds.mp hb _ hδ)))).exists
  filter_upwards [Metric.tendsto_nhds.mp hk _ hδ] with j hj
  have h3 : dist (F j) (A i j) ≤ c / i := by rw [dist_eq_norm]; exact hi j
  change c / i < ε/3 at h1
  linarith [dist_triangle (F j) (A i j) u, dist_triangle (A i j) (B i) u]

#print axioms XuGap.EnergyUnits.edge_joint_zero
#print axioms XuGap.EnergyUnits.edge_remove_inner
#print axioms XuGap.EnergyUnits.edge_diagonal

end EnergyUnits
end XuGap
