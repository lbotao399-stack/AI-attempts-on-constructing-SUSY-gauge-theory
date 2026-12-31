import LocalRows.Bonds

/-! The polynomial direction weight on the original coarse torus. Transporting the bound to the other endpoint costs a power of one plus the actual pseudodistance. -/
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

open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (distance_add distance_reverse distance_self)
open AxialCopies (cell)
open HeldChart (left)
variable {P : ℕ} {o : ActualNativeFaceSelectorBall851.Site m}
    {L : Link m → E →L[ℝ] (Fin 3 → ℝ)} {y z : Site m} {W : ℝ}

def tau (P : ℕ) (o : ActualNativeFaceSelectorBall851.Site m) (z : Site m) :=
  (1+(nativeSupDist (anchor z) o:ℝ))^P

theorem tau_one : 1 ≤ tau P o z := one_le_pow₀ (by simp)

theorem tau_nn : 0 ≤ tau P o z := zero_le_one.trans tau_one

theorem tau_move (r : nativeSupDist (anchor y) (anchor z) ≤ B₀) :
    tau P o z ≤ (1+(B₀:ℝ))^P*tau P o y := by
  have d : nativeSupDist (anchor z) o ≤ B₀ + nativeSupDist (anchor y) o :=
    (distance_add _ _ _).trans (Nat.add_le_add_right ((distance_reverse _ _).trans r) _)
  have u : (nativeSupDist (anchor z) o:ℝ) ≤ B₀ + (nativeSupDist (anchor y) o:ℝ) := by
    exact_mod_cast d
  rw [tau,tau,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) B₀)
    (Nat.cast_nonneg (α := ℝ) (nativeSupDist (anchor y) o))]

def scale (P B₀ : ℕ) (W : ℝ) (o : ActualNativeFaceSelectorBall851.Site m) (y : Site m) :=
  W*((1+(B₀:ℝ))^P*tau P o y)

theorem scale_nn (hw : 0 ≤ W) : 0 ≤ scale P B₀ W o y :=
  mul_nonneg hw (mul_nonneg (by positivity) tau_nn)

theorem nearby (hw : 0 ≤ W) (le : ∀ e, ‖L e‖ ≤ W*tau P o e.1)
    (r : nativeSupDist (anchor y) (anchor b.1) ≤ B₀) :
    ‖L b‖ ≤ scale P B₀ W o y :=
  (le b).trans (mul_le_mul_of_nonneg_left (tau_move r) hw)

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.tau
#print axioms XuGap.LocalRows.tau_one
#print axioms XuGap.LocalRows.tau_nn
#print axioms XuGap.LocalRows.tau_move
#print axioms XuGap.LocalRows.scale
#print axioms XuGap.LocalRows.scale_nn
#print axioms XuGap.LocalRows.nearby
