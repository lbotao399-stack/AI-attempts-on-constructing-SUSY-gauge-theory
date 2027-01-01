import Su2Spatial.UniformCells

/-! Rows have a common spatial extraction for every cylinder, including all the coefficients that will be used later for the thermal extraction. -/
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

structure spatialFamily (R : ℕ → ℕ → FixedRegulator) (β m : ℝ) : Prop where
  beta : ∀ t j, (R t j).beta = β
  time : ∀ t j i, (R t j).geometry.n.time = (R t i).geometry.n.time
  inner : ∀ t, Tendsto (fun j => (R t j).geometry.n.space) atTop atTop
  outer : Tendsto (fun t => (R t 0).geometry.n.time) atTop atTop
  words : ∀ t, commonWords (R t) m

variable {R : ℕ → ℕ → FixedRegulator} {β : ℝ}

theorem spatialFamily.extract (h : spatialFamily R β m) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    spatialFamily (R ∘ φ) β m :=
  ⟨fun t => h.beta (φ t),fun t => h.time (φ t),fun t => h.inner (φ t),
    h.outer.comp hφ.tendsto_atTop,fun t => h.words (φ t)⟩

theorem spatialFamily.large (h : spatialFamily R β m) (b : ℕ) :
    ∀ᶠ t in atTop, ∀ᶠ j in atTop, surrounds b (R t j).geometry.n := by
  filter_upwards [h.outer.eventually (eventually_gt_atTop (2*b))] with t ht
  filter_upwards [(h.inner t).eventually (eventually_gt_atTop (2*b))] with j hj
  exact ⟨hj,by rw [h.time t j 0]; exact ht⟩

theorem spatialFamily.cost (h : spatialFamily R β m) (hm : 0 < m) (hu : m ≤ 1)
    (v : Fin k → CoverSlot) {c : (CellLink b → SU2) → ℂ}
    (hc : Measurable c) {M : ℝ} (hM : 0 ≤ M) (bc : ∀ W, ‖c W‖ ≤ M) (t : ℕ) :
    ‖spatialRead (R t) m (localWord (cellScalar c) v)‖ ≤ M * (Real.sqrt m⁻¹)^k := by
  apply le_of_tendsto (cell_patch_limit (h.words t) v hc bc).norm
  refine .of_forall fun j => ?_
  obtain ⟨hf,hb⟩ := patch_cost (R t j) m v (cellMap b _) hc hM bc
  exact (test_total hm hu le_rfl Set.univ hf).2.2.trans hb

theorem spatialFamily.dense (h : spatialFamily R β m) (hm : 0 < m) (hu : m ≤ 1)
    (b N : ℕ) :
    ∃ D : Set ((CellLink b → SU2) → ℂ), D.Countable ∧
      (∀ c ∈ D, Measurable c ∧ ∀ W, ‖c W‖ ≤ (N:ℝ)) ∧
      ∀ c : (CellLink b → SU2) → ℂ, Measurable c → (∀ W, ‖c W‖ ≤ (N:ℝ)) →
        ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ a ∈ D, ∀ v : Fin k → CoverSlot, ∀ᶠ t in atTop,
          ‖spatialRead (R t) m (localWord (cellScalar c) v) -
            spatialRead (R t) m (localWord (cellScalar a) v)‖ < ε := by
  obtain ⟨D,hD,hb,ha⟩ := patch_dense (CellLink b) β m N hm hu (Nat.cast_nonneg N)
  refine ⟨D,hD,hb,?_⟩
  intro c hc bc k ε hε
  obtain ⟨a,had,he⟩ := ha c hc bc k (ε/2) (half_pos hε)
  obtain ⟨ham,ba⟩ := hb a had
  refine ⟨a,had,?_⟩
  intro v
  filter_upwards [h.large b] with t ht
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_tendsto ((cell_patch_limit (h.words t) v hc bc).sub
    (cell_patch_limit (h.words t) v ham ba)).norm
  filter_upwards [ht] with j hj
  exact (he (R t j) (h.beta t j) _ (cellMap.injective hj) v).le

end Thermal.Su2Construction
end
