import GroupedPaths.ReadSeries
import GroupedPaths.LiftTable

/-! The actual stored links determine every lifted line and grouped defect. A factor two in length pays for the direct route as well. The auxiliary filling plaquettes are absent from these reads. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
  ActualNativeCanonicalLiftPath851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
  ActualNativeSignedPathStokes948 ActualNativeSameLiftSeam851 ActualNativeAdjointPathLipschitz851
  ActualNativeGroupedPathPrice851 ActualCanonicalCovariantProduct851
variable {n : ℕ} [NeZero n] {α : ℝ}
variable {Ω : Type} {U : Ω → Config n} {δ : ℝ}
variable {I J K : Type} {X : I → Site n} {Y : J → Site n} {Z : K → Site n}

theorem reads_length (x : Site n) (p : List Step) : (actualRouteReads x p).length = p.length := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih => simp only [actualRouteReads,List.length_cons,ih]

theorem defect_length (x : Site n) (z w : LiftVector) :
    ((actualProductReads x z w).length : ℝ) ≤ 2*(steps z+steps w) := by
  have e : (canonicalRoute (z+w)).length ≤ (canonicalRoute z).length+(canonicalRoute w).length := by
    rw [canonicalRoute_length, canonicalRoute_length, canonicalRoute_length,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le (z i) (w i)
  have v : ((canonicalRoute (z+w)).length : ℝ) ≤ steps z+steps w := by
    unfold steps
    exact_mod_cast e
  unfold actualProductReads
  rw [List.length_append, reads_length, reads_length, List.length_append, Nat.cast_add, Nat.cast_add]
  change (steps z + steps w) + ((canonicalRoute (z+w)).length : ℝ) ≤ _
  rw [two_mul]
  exact add_le_add le_rfl v

theorem LiftKernel.line_reads (F : LiftKernel α) (x : Site n) (i j : Fin 3) :
    (F.line U x i j).reads U := by
  intro z
  refine ⟨actualRouteReads x (canonicalRoute z), ?_, fun u v eq => ?_⟩
  · rw [reads_length]
    exact (le_mul_of_one_le_left (steps_nn z) (by norm_num : (1:ℝ) ≤ 2))
  · exact congrArg (F.coeff z * ·) (actualRouteEntryReads (U u) (U v) x _ i j eq)

theorem LiftKernel.defect_reads (F G : LiftKernel α) (h : WeakChart U δ)
    (x : Site n) (i j : Fin 3) : (F.defect G h x i j).reads U :=
  fun p => ⟨actualProductReads x p.1 p.2, defect_length x p.1 p.2,
    fun u v eq => actualProductReadDetermines (U u) (U v) _ _ _ _ _ _ _ eq⟩

theorem LiftTable.lines_reads (F : LiftTable α X Y) : (F.lines U).reads U :=
  fun i j => (F.get i.1 j.1).line_reads _ _ _

theorem LiftTable.error_reads [Fintype J] (F : LiftTable α X Y) (G : LiftTable α Y Z)
    (h : WeakChart U δ) : (F.error G h).reads U :=
  fun i k => Entry.reads.collect
    (fun j => (F.get i.1 j).defect_reads (G.get j k.1) h (X i.1) i.2 k.2)
    (hasSum_fintype _).summable

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.reads_length
#print axioms XuGap.GroupedPaths.defect_length
#print axioms XuGap.GroupedPaths.LiftKernel.line_reads
#print axioms XuGap.GroupedPaths.LiftKernel.defect_reads
#print axioms XuGap.GroupedPaths.LiftTable.lines_reads
#print axioms XuGap.GroupedPaths.LiftTable.error_reads
