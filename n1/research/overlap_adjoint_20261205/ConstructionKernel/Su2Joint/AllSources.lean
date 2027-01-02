import Su2Joint.Complete

/-! The same complete tagged density has the specified physical coefficients on every coarse gauge fiber after every finite number of steps. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {J : Type} [DecidableEq J] [Fintype J]
variable (r : FixedRegulator) (j : ℕ) (m : ℝ)
  (F : Config (Block.period r j) → J → Test (Slot (Block.period r j)))
  (b : ∀ t i, Bounded (Block.period r j) (fun U => F U t i))

theorem complete_fiber (V : r.gaugeConfig) {k : ℕ} (q : Fin k → J) (p : Bra r.slots) :
    ((recorded r j (loadRows F b (actual (refined r j) m))).extract
      (List.ofFn q)).physical.read V p =
    ∫ w, let U := (history r j).assemble (w,V)
         (-1:ℂ)^(k*(k-1)/2) * ((gaugeDensity r.beta U:ℂ) *
           fieldKet U m (pull (Block.dilation r j U) (covariance j) p * blade (F U ∘ q)))
      ∂(history r j).law := by
  rw [recorded_physical,iterated_fiber]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro w
  dsimp only
  rw [loaded_read,exact_read,(refinement r j).2.2]

theorem complete_tower (ρ : Weights J) (hm : m ∈ Set.Icc (0:ℝ) 1) :
    (recorded r j (loadRows F b (actual (refined r j) m))).cost ρ ≤
      Real.exp ((81^j * (6 * Real.log 2 + 6*r.beta - 12 + 24*(2-m))) * (r.geometry.n:ℝ)^4 +
        2 * ∑ t, ρ.value t * (⨆ U, len (F U t))) := by
  rw [← extensive]
  have h := complete_cost (refined r j) m F b ρ hm
  rw [(refinement r j).2.2] at h
  exact (recorded_cost _ _ _ _).trans h

end XuGap.Su2Construction.Joint
end
