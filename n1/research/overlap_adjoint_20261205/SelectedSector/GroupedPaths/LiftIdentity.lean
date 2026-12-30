import GroupedPaths.LiftRelabel

/-! The zero-displacement identity has the genuine empty parallel transport, including the antiperiodic factor. -/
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

open ActualNativeSignedPathSeam948

theorem empty_route : canonicalRoute 0 = [] := by
  simp [canonicalRoute,axisRoute]

theorem empty_entry (U : Config n) (x : Site n) (i j : Fin 3) :
    actualRouteEntry U x (canonicalRoute 0) i j = if i=j then 1 else 0 := by
  rw [actualRouteEntry, empty_route]
  simp only [signedPathSeam, signedTransport, one_mul, adjoint_one, Matrix.one_apply]

variable {E : LiftTable α X X} [DecidableEq I]

def LiftTable.isUnit (E : LiftTable α X X) : Prop :=
  ∀ i k v, (E.get i k).coeff v = if i=k ∧ v=0 then 1 else 0

theorem LiftTable.isUnit.matrix (e : E.isUnit) (u : Ω) :
    (E.lines U).read u = 1 := by
  classical
  ext ⟨i,p⟩ ⟨k,q⟩
  rw [Matrix.one_apply]
  change (∑' v, (E.get i k).coeff v * actualRouteEntry (U u) (X i) (canonicalRoute v) p q) = _
  rw [tsum_eq_single 0]
  · rw [e,empty_entry]
    by_cases h : i = k <;> simp [h]
  · intro v hv
    rw [e, if_neg (fun h => hv h.2), zero_mul]

theorem LiftTable.isUnit.native {L : Type} [DecidableEq L] (e : E.isUnit)
    (l : L ≃ I × Fin 3) (u : Ω) : E.native U l l u = 1 := by
  rw [LiftTable.native,e.matrix,Matrix.submatrix_one_equiv]

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.empty_route
#print axioms XuGap.GroupedPaths.empty_entry
#print axioms XuGap.GroupedPaths.LiftTable.isUnit
#print axioms XuGap.GroupedPaths.LiftTable.isUnit.matrix
#print axioms XuGap.GroupedPaths.LiftTable.isUnit.native
