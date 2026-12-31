import AxialCopies.Unique

/-! An off-roster variation fixes every ordered argument and hence the chosen frames and connector exactly, even away from the analytic chart. -/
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

open PhysicalWindows
variable {V : Config n} {z : Coordinate n}

omit [NeZero n] in
theorem fixed_word {w : List (Link n × Bool)} (h : z.1 ∉ PatchGap.possible w) (s : ℝ) :
    PatchGap.word (PatchGap.vary V z s) w = PatchGap.word V w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    have k : e.1 ≠ z.1 := fun u => h (by simp [PatchGap.possible,u])
    have b : z.1 ∉ PatchGap.possible w := fun u => h (by simpa [PatchGap.possible,k.symm] using u)
    rw [PatchGap.word,PatchGap.word,ih b]
    simp only [PatchGap.value,PatchGap.vary,if_neg k]

variable (p : PatchGap.Predictor n S T J K I)

theorem fixed_prediction (h : z.1 ∉ p.links) (s : ℝ) :
    predict p (PatchGap.vary V z s) = predict p V := by
  have a (x y : S) (j : J) := fixed_word (V := V) (z := z) (w := p.l.list x y j)
    (fun t => h (p.left_read x y j t)) s
  have b (x y : T) (j : K) := fixed_word (V := V) (z := z) (w := p.r.list x y j)
    (fun t => h (p.right_read x y j t)) s
  have c (i : I) := fixed_word (V := V) (z := z) (w := p.run i)
    (fun t => h (p.connector_read i t)) s
  simp only [predict,PatchGap.Predictor.matrix,PatchGap.Fan.inputs,a,b,c]

theorem no_response (h : z.1 ∉ p.links) (i : Fin 3) :
    PatchGap.rightRead (predict p) V i z = 0 := by
  have a : PatchGap.slope (predict p) V z = 0 := by
    unfold PatchGap.slope
    simp only [fixed_prediction p h]
    exact (hasDerivAt_const (0:ℝ) (fundamental (predict p V))).deriv
  rw [PatchGap.rightRead,a,zero_mul,map_zero]

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.fixed_word
#print axioms XuGap.AxialCopies.fixed_prediction
#print axioms XuGap.AxialCopies.no_response
