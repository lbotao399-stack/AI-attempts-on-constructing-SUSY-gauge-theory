import TreeSlice.Walk

/-! Telescope the group chord without losing a factor at each visit. Tree paths on the original slice contribute the identity. -/
namespace XuGap.TreeSlice
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open PatchGap (word letters letter gauge transport)
open AxialCopies (distance distance_one triangle left_iso right_iso)
open Filter Topology
open scoped Matrix.Norms.Operator
variable {n : ℕ} [NeZero n] {x y : Site n} {p q : List Step}
    {g : Site n → SU2} {U : Config n} {δ : ℝ}

omit [NeZero n] in
theorem product (a b : SU2) : chord (a*b) ≤ chord a + chord b := by
  have h := triangle (a*b) (1*b) 1
  rw [right_iso,one_mul,distance_one,distance_one,distance_one] at h
  exact h

omit [NeZero n] in
theorem oriented (v : Bool) (g : SU2) : chord (AxialCopies.orient v g) = chord g := by
  cases v <;> simp [AxialCopies.orient,AxialCopies.flip_chord]

theorem bound (a : ∀ e ∈ pathReads x p, chord (U e) ≤ δ) :
    chord (travel U x p) ≤ p.length * δ := by
  induction p generalizing x with
  | nil => simp [empty,AxialCopies.unit_chord]
  | cons s p ih =>
    rw [cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    refine (product _ _).trans (add_le_add ?_ (ih fun e h => a e ?_))
    · rw [oriented]; exact a _ (by simp [pathReads])
    simp [pathReads,h]

theorem flat (a : ∀ e ∈ pathReads x p, U e = 1) : travel U x p = 1 := by
  induction p generalizing x with
  | nil => exact empty _ _
  | cons s p ih =>
    rw [cons,ih (fun e h => a e (by simp [pathReads,h])),
      a _ (by simp [pathReads]),mul_one]
    simp [AxialCopies.orient]

theorem lower {N : ℕ} (hd : 0 ≤ δ) (h : p.length ≤ N)
    (a : ∀ e ∈ pathReads x p, chord (U e) ≤ δ) :
    chord (travel U x p) ≤ (N:ℝ) * δ :=
  (bound a).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hd)

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.product
#print axioms XuGap.TreeSlice.oriented
#print axioms XuGap.TreeSlice.bound
#print axioms XuGap.TreeSlice.flat
#print axioms XuGap.TreeSlice.lower
