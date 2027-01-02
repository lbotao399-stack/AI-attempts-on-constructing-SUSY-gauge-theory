import LocalRows.Ceiling

/-! Use the selected central curvature and noise to recover one factor of the coupling also at order zero. -/
namespace XuGap.LocalRows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open HeldChart (speed)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {x : E} {t D A B : ℝ} {f : E → Y} {g : E → Z}

open AxialCopies (Geometry Terms Admitted Bonds Squares center frame copied entries slopeCap
  predict orient output)
open PhysicalWindows (Coordinate liveLinks parents keep held)
open PatchGap (Bond Data Plaquette potential coord gauge rows)
open ActualNativeFaceSelectorBall851 hiding Site
variable {l m : ℕ} [NeZero l] [NeZero m] {H S T J K I : Type}
    [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {d : Terms H l m} {V : Config m}
    {G : H → Link m → Site (l*m) → SU2}
    {tree live : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B₀ M : ℕ} {s : Finset (Bond S T I)} {k δ r w : ℝ} {h i : H}
    {b : Link m} {p p' : Plaquette (l*m)} {α : Fin 3} {j : Fin 2}

open PatchGap (price projectionCost projection_nn)
open AxialCopies (meanCeiling conversion)

def mismatch (F C : ℕ) (s : Finset (Bond S T I)) :=
  conversion + meanCeiling s (max F C) * price (max F C)

theorem mismatch_nn : 0 ≤ mismatch F C s :=
  add_nonneg AxialCopies.conversion_nn (mul_nonneg
    (Finset.sum_nonneg fun _ _ => AxialCopies.meanCost_nn _ _) (PatchGap.price_nn _))

def amplitude (B₀ F C : ℕ) (k : ℝ) (s : Finset (Bond S T I)) :=
  max 1 ((∑ c, projectionCost c) * (2 * (1 + mismatch F C s * (16*B₀)) * |k|))

theorem amplitude_one : 1 ≤ amplitude B₀ F C k s := le_max_left _ _

theorem amplify (c : Fin 3) (ht : 0 ≤ t) (nn : 0 ≤ δ) (bd : δ ≤ k*t) :
    max (projectionCost c * (2*δ))
      (projectionCost c * (2*(mismatch F C s * (16*B₀*δ)))) ≤
      t * amplitude B₀ F C k s := by
  have u : projectionCost c ≤ ∑ i, projectionCost i :=
    Finset.single_le_sum (f := projectionCost) (fun i _ => projection_nn i) (Finset.mem_univ c)
  have h := mismatch_nn (F := F) (C := C) (s := s)
  have e := bd.trans (mul_le_mul_of_nonneg_right (le_abs_self k) ht)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
  rw [mul_left_comm t,← mul_assoc t,mul_comm t,mul_assoc]
  apply max_le
  · refine mul_le_mul u ?_ (by positivity) ((projection_nn c).trans u)
    nlinarith [mul_nonneg (mul_nonneg h (by positivity : 0 ≤ 16*(B₀:ℝ))) (mul_nonneg (abs_nonneg k) ht)]
  refine mul_le_mul u ?_ (by positivity) ((projection_nn c).trans u)
  nlinarith [mul_le_mul_of_nonneg_left e
    (mul_nonneg h (by positivity : 0 ≤ 16*(B₀:ℝ)))]

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.mismatch
#print axioms XuGap.LocalRows.mismatch_nn
#print axioms XuGap.LocalRows.amplitude
#print axioms XuGap.LocalRows.amplitude_one
#print axioms XuGap.LocalRows.amplify
