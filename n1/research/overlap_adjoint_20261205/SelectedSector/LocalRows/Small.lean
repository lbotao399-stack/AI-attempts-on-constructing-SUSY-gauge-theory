import LocalRows.Source

/-! Selected direct plaquettes, their retained targets and the noise row have one common central amplitude. The auxiliary cutoff does not change the noise on this set. -/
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

variable (q : Admitted a d V seeds h F C R B₀ s t δ r k) (bs : Bonds a F C R s)

variable [Fintype H]

include q in
theorem central_square (sq : Squares a M) (margin : (↑(2*M+1):ℝ) ≤ 10*r)
    (keep : (i,Sum.inl (p,j,α)) ∈ parents (liveLinks l m (center l) seeds tree r) (potential a.read))
    (target : p' = p ∨ p' ∈ a.target i p) (c : Fin 3) (Y : Terms H l m) :
    ‖(data a live G F C w Y V).k i p' c‖ ≤ t*amplitude B₀ F C k s := by
  rw [Real.norm_eq_abs]
  exact (AxialCopies.selected_square q sq margin keep target c).trans
    ((le_max_left _ _).trans (amplify c q.pos.le q.nn q.bound))

include q bs in
theorem central_bond
    (inside : Inside a (liveLinks l m (center l) seeds tree r) G F C w V)
    (keep : (i,Sum.inr (b,α)) ∈ parents (liveLinks l m (center l) seeds tree r) (potential a.read))
    (c : Fin 3) (Y : Terms H l m) :
    ‖(data a (liveLinks l m (center l) seeds tree r) G F C w Y V).bond i b c‖ ≤
      t*amplitude B₀ F C k s := by
  rw [(agreement inside).self_of_nhds Y,Real.norm_eq_abs]
  exact ((AxialCopies.selected_bond q bs keep).1 c).trans
    ((le_max_right _ _).trans (amplify c q.pos.le q.nn q.bound))

variable {P : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ D)
include ht hd in
theorem Jet.small {f : E → ℝ} (a : Jet N x t D A f) (p : 1 ≤ P) (b : ‖f x‖ ≤ t*P) :
    WickJets.priced N x (A*D) (t*P) f := by
  refine ⟨a.motion.1,fun i hi => ?_⟩
  by_cases h0 : i = 0
  · subst i
    simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul] using b
  refine (a.motion.2 i (by omega) hi).trans ?_
  rw [mul_left_comm _ t]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (pow_nonneg (mul_nonneg a.nn hd) _) p) ht

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.central_square
#print axioms XuGap.LocalRows.central_bond
#print axioms XuGap.LocalRows.Jet.small
