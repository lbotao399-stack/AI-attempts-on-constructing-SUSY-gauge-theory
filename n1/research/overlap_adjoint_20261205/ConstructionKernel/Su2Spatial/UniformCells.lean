import Su2Spatial.Coordinates

/-! A single norm estimate for all sufficiently large spatial lengths and all sufficiently low temperatures at the same positive regulator mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

theorem cellTest.spatial (h : cellTest b P) : localTest b P := by
  induction h with
  | zero => exact .zero
  | add _ _ hf hg => exact .add hf hg
  | word c x hc hb hx => exact .word c x hc.1 hb (fun i => (hx i).cube)

theorem cellTest.cost (h : cellTest b P) (m : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : FixedRegulator, surrounds b s.geometry.n → testNorm s m (P s) ≤ M := by
  induction h with
  | zero => exact ⟨0,le_rfl,fun _ _ => (test_zero _ _).le⟩
  | add h g u v =>
    obtain ⟨M,hM,h₁⟩ := u
    obtain ⟨N,hN,h₂⟩ := v
    exact ⟨M+N,add_nonneg hM hN,fun s hs =>
      (test_triangle (h.spatial.finite s m) (g.spatial.finite s m)).trans
        (add_le_add (h₁ s hs) (h₂ s hs))⟩
  | @word k c x hc hb _ =>
    obtain ⟨f,hf,⟨M,hM⟩,he⟩ := cell_coordinates hc hb
    refine ⟨|M| * (Real.sqrt m⁻¹)^k,by positivity,?_⟩
    intro s hs
    unfold localWord
    rw [he s hs]
    exact (patch_cost s m x (cellMap _ _) hf (abs_nonneg M)
      (fun u => (hM u).trans (le_abs_self M))).2

theorem cellTest.bound (h : cellTest b P) (hm : 0 < m) (hu : m ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : FixedRegulator, surrounds b s.geometry.n →
      testNorm s m (P s) ≤ M ∧ ‖testIntegral s m (P s) Set.univ‖ ≤ M ∧
      ‖timePair s m (P s) (P s)‖ ≤ M^2 ∧ max 0 (-(timePair s m (P s) (P s)).re) ≤ M^2 := by
  obtain ⟨M,hM,hb⟩ := h.cost m
  exact ⟨M,hM,fun s hs => ⟨hb s hs,h.spatial.estimate hm hu (hb s hs)⟩⟩

theorem cell_patch_limit (hr : commonWords r m) (v : Fin k → CoverSlot)
    {c : (CellLink b → SU2) → ℂ} (hc : Measurable c)
    {M : ℝ} (bc : ∀ W, ‖c W‖ ≤ M) :
    Tendsto (fun j => testIntegral (r j) m (patchWord (r j) v (cellMap b (r j).geometry.n) c)
      Set.univ) atTop (𝓝 (spatialRead r m (localWord (cellScalar c) v))) :=
  (hr b k v _ (cellScalar.locality c).1 (cellScalar.borel hc bc)).tendsto_limUnder

end Thermal.Su2Construction
end
