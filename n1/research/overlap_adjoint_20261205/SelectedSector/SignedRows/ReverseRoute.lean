import SignedRows.RouteRadius

/-! Reversing an oriented occurrence preserves exactly its stored reads, in reverse order. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativePathEdit948 ActualNativeCanonicalLiftPath851 ActualNativeGroupedPathPrice851
  ActualCanonicalCovariantProduct851 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m : ℕ} [NeZero m]

def backwards (p : List Step) := p.reverse.map reverseStep

theorem backwards_length (p : List Step) : (backwards p).length = p.length := by
  simp [backwards]

theorem backwards_site (x : Site m) (p : List Step) :
    endSigned (endSigned x p) (backwards p) = x := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    rw [endSigned, show backwards (s::p) = backwards p ++ [reverseStep s] by simp [backwards],
      endSigned_append, ih, endSigned, endSigned, cancel_end]

theorem reverse_link (x : Site m) (s : Step) :
    stepStoredLink (stepEnd x s) (reverseStep s) = stepStoredLink x s := by
  rcases s with i|i <;> simp [stepEnd, stepStoredLink, reverseStep, retreat_advance]

theorem backwards_reads (x : Site m) (p : List Step) :
    actualRouteReads (endSigned x p) (backwards p) = (actualRouteReads x p).reverse := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    rw [endSigned, show backwards (s::p) = backwards p ++ [reverseStep s] by simp [backwards],
      routeReads_append, ih, backwards_site, actualRouteReads, actualRouteReads, reverse_link,
      actualRouteReads, List.reverse_cons]

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.backwards
#print axioms XuGap.SignedRows.backwards_length
#print axioms XuGap.SignedRows.backwards_site
#print axioms XuGap.SignedRows.reverse_link
#print axioms XuGap.SignedRows.backwards_reads
