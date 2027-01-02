import GoldRatio
import GoldAscoli

/-! # A common compact set of retained gauge tests

The fixed data are the retained cell, an upper bound on the last
coupling times the kernel penalty, and an upper bound on the absolute
source integral divided by the vacuum. All other kernel data, the
depth, the lag and both source functions may vary.
-/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section

def retainedTests (a : Side) (D M : ℝ) : Set C(GaugeField (a*2),ℂ) :=
  let A := 2 * D * Fintype.card (Edge (Site (More a)))
  {g | (∀ V, ‖g V‖ ≤ Real.exp A ^ 2 * M) ∧
    (∀ V W, ‖g V - g W‖ ≤ 2 * A * (Real.exp A ^ 2 * M) * dist V W)}

private theorem closed_test_bounds {X : Type} [MetricSpace X] (C L : ℝ) :
    IsClosed {g : C(X,ℂ) | (∀ V, ‖g V‖ ≤ C) ∧ (∀ V W, ‖g V - g W‖ ≤ L * dist V W)} := by
  rw [Set.setOf_and]
  apply IsClosed.inter
  · rw [Set.setOf_forall]
    exact isClosed_iInter fun V => isClosed_le (continuous_eval_const V).norm continuous_const
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun V => isClosed_iInter fun W =>
      isClosed_le ((continuous_eval_const V).sub (continuous_eval_const W)).norm continuous_const

theorem retainedTests_compact (a : Side) (D M : ℝ) :
    UniformEquicontinuous ((↑) : retainedTests a D M → GaugeField (a*2) → ℂ) ∧
      IsCompact (retainedTests a D M) := by
  let A := 2 * D * Fintype.card (Edge (Site (More a)))
  let C := Real.exp A ^ 2 * M
  let L := 2 * A * C
  have hc : IsClosed (retainedTests a D M) := closed_test_bounds C L
  have h := continuous_map_compact (C:=C) (L:=L) (retainedTests a D M) (fun _ hf => hf)
  rw [hc.closure_eq] at h
  exact h

theorem retainedTests_subsequence {a : Side} {D M : ℝ}
    (g : ℕ → C(GaugeField (a*2),ℂ)) (hg : ∀ n, g n ∈ retainedTests a D M) :
    ∃ f ∈ retainedTests a D M, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 f) :=
  (retainedTests_compact a D M).2.tendsto_subseq hg

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ) (i d : ℕ)
    {D M : ℝ} (hD : |β (i+1)*K.bind.penalty| ≤ D) (hM : 0 ≤ M)
include hD hM

theorem goldPush_ratio_mem (lag : ℕ) {f z : Orbit (cell m B R.L (i+(d+1))) → ℂ}
    (hf : Integrable f (city _)) (hz : Integrable z (city _)) (hn : ∀ u, 0 ≤ z u)
    (hne : (∫ u, z u ∂city _) ≠ 0)
    (hI : (∫ u, ‖f u‖ ∂city _) ≤ M * ‖∫ u, z u ∂city _‖)
    (g : C(GaugeField (cell m B R.L i * 2),ℂ))
    (hg : ∀ s, g (readLinks s) = goldPush G m B β i (d+1) lag f s /
      goldPush G m B β i (d+1) lag z s) : g ∈ retainedTests (cell m B R.L i) D M := by
  let u := fun V : GaugeField (cell m B R.L i * 2) =>
    (show Orbit (cell m B R.L i) from (portLinks V,Classical.arbitrary _))
  have he (V) : readLinks (u V) = V := rfl
  obtain ⟨hb,hl⟩ := goldPush_ratio G m B β i d hD hM lag hf hz hn hne hI
  constructor
  · intro V
    have h := hb (u V)
    dsimp only at h
    rw [← hg,he] at h
    exact h
  · intro V W
    have h := hl (u V) (u W)
    dsimp only at h
    rw [← hg,← hg,he,he] at h
    exact h

theorem retainedBeam_compact_test {b : ℝ} {w : SU2 → ℝ}
    (h : ChiralEntry (cell m B R.L (i+(d+1))) b w)
    {O : GaugeField (cell m B R.L (i+(d+1))*2) → Grassmann (cell m B R.L (i+(d+1)))}
    (ho : Tame O)
    (hI : (∫ u, ‖sourceBeam b w O u‖ ∂city _) ≤
      M * ‖∫ u, sourceBeam (N:=cell m B R.L (i+(d+1))) b w (fun _ => 1) u ∂city _‖) :
    let Z := retainedBeam G m B β i (d+1) b w (fun _ => 1)
    let Y := retainedBeam G m B β i (d+1) b w O
    ∃ g ∈ retainedTests (cell m B R.L i) D M,
      (∀ s, g (readLinks s) = Y s / Z s) ∧ (∀ s, Z s * g (readLinks s) = Y s) ∧
      (∫ s, Z s * g (readLinks s) ∂city _) / (∫ s, Z s ∂city _) = expectation b w O := by
  obtain ⟨g,hg,he,hq⟩ := retainedBeam_continuous G m B β i d h ho
  refine ⟨g,?_,hg,he,hq⟩
  exact goldPush_ratio_mem G m B β i d hD hM 0 (sourceBeam_read h ho).1
    (sourceBeam_read h (tame_const 1)).1 (sourceBeam_vacuum_nonneg h)
    (ne_of_eq_of_ne (sourceBeam_read h (tame_const 1)).2 (h.finite ho).2) hI g hg

end
end Paper.Occupied
