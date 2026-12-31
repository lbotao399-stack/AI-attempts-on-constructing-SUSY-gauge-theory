import AxialCopies.Mean
import AxialCopies.Selected
import AxialCopies.Curvature

/-! Compare the true minimizing predictor and the copied coarse link in one fixed gauge. Rotation back and reversal preserve the chord exactly. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
variable {n : ℕ} [NeZero n]
open Filter Topology
open scoped Matrix.Norms.Operator
variable {S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]

open PatchGap (Input Bond price)
variable {N F C : ℕ} {δ : ℝ}

variable {p : PatchGap.Predictor n S T J K I} {U : Config n} {g : Site n → SU2}

theorem predictor_chord (w : p.WeakPatch U g F C δ) :
    chord (PatchGap.transport (g p.start) (g p.finish) (predict p U)) ≤
      meanCost p.b (max F C) * (price (max F C)*δ) := by
  have h := (p.ready U g w).self_of_nhds
  have u := ((p.realized _ h).2 _).mp (p.chosen_gauge _ g (predicts p U))
  have v := (p.size _ ((p.start,0),0) w.length w.test w.nn w.small).base
  exact (normalized_bound p.b (max F C) h.1 u (v.trans w.inside.le)).trans
    (mul_le_mul_of_nonneg_left v (meanCost_nn _ _))

theorem weak_chord {q : SU2} (h : ‖fundamental q-1‖ ≤ δ) :
    chord q ≤ conversion*δ := by
  rw [← distance_one]
  change norm₂ (fundamental q-fundamental 1) ≤ _
  rw [fund_one]
  exact (convert_norm _).trans (mul_le_mul_of_nonneg_left h conversion_nn)

theorem mismatch (a b q u : SU2) (j : Bool) :
    chord (orient j u * (orient j q)⁻¹) ≤
    chord (PatchGap.transport a b u) + chord (PatchGap.transport a b q) := by
  have h : chord (orient j u * (orient j q)⁻¹) = distance u q := by
    cases j
    · simp only [orient,Bool.false_eq_true,if_false,inv_inv]
      rw [cyclic,relative,reverse]
    exact relative _ _
  have m := triangle (PatchGap.transport a b u) 1 (PatchGap.transport a b q)
  rw [distance_one,reverse 1,distance_one] at m
  rw [h]
  refine le_trans ?_ m
  rw [PatchGap.transport,PatchGap.transport,right_iso,left_iso]

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.predictor_chord
#print axioms XuGap.AxialCopies.weak_chord
#print axioms XuGap.AxialCopies.mismatch
