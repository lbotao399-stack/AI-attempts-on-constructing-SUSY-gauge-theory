import StressReadings.Euclidean

/-! From the original ordered lattice data to the positive imaginary boundary path. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {k : ℕ}
open Complex

def shiftedPoint (x : Points k) (ε : ℝ) : Config k :=
  fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0

theorem shifted_mem (x : Points k) {ε : ℝ} (e : 0 < ε) : shiftedPoint x ε ∈ tube k := by
  have he : shiftedPoint x ε = pt x (ε * I) := by
    funext j μ
    by_cases h : μ = 0
    · simp [shiftedPoint,pt,h]; ring
    · simp [shiftedPoint,pt,h]
  rw [he]
  exact pt_mem _ (by simpa [LatticeGap.upper] using e)

def boundary (a : Data k) (h : Fin k → Test) (ε : ℝ) :=
  ∫ x : Points k, recover a (shiftedPoint x ε) * ∏ j, h j (x j)

theorem boundary_limit {P : Programme} (tie : P.Tie) (s : Selection P.R)
    (V : Fin k → Label) (hk : 0 < k) (h : Fin k → Test) (hc : ∀ j, HasCompactSupport (h j)) :
    Tendsto (boundary (sample s.S V) h) (𝓝[>] 0)
      (𝓝 ⟪((P.limit s).T.Ω : (P.limit s).T.H),
        ((List.ofFn fun j => (P.limit s).T.field ((P.limit s).read (V j)) (h j)).prod
          (P.limit s).T.Ω : (P.limit s).T.H)⟫_ℂ) := by
  refine ((tie.continues s k V).2 h hc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε e
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact congrArg (fun z : ℂ => z * ∏ j, h j (x j)) (recover_eq tie s V hk (shifted_mem x e)).symm

theorem narrow : Tendsto width atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨width_zero, Eventually.of_forall width_pos⟩

/-- No linearity of the chosen representatives is used. -/
def representative {P : Programme} (tie : P.Tie) (s : Selection P.R) :
    (P.limit s).T.L → Label :=
  Function.surjInv (tie.onto s)

theorem representative_spec {P : Programme} (tie : P.Tie) (s : Selection P.R) :
    Function.RightInverse (representative tie s) (P.limit s).read :=
  Function.rightInverse_surjInv (tie.onto s)

#print axioms StressReadings.shiftedPoint
#print axioms StressReadings.shifted_mem
#print axioms StressReadings.boundary
#print axioms StressReadings.boundary_limit
#print axioms StressReadings.narrow
#print axioms StressReadings.representative
#print axioms StressReadings.representative_spec

end StressReadings
