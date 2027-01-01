import WeightedTree.Equivalence

/-! For arbitrary physical rows, evaluate the original rows at the reconstructed field and rotate every slot with the same assigned frame. The reduced fermion matrix uses only retained links. -/
namespace XuGap.WeightedTree
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge
open MeasureTheory
open scoped Matrix
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n) (β m : ℝ)
open TreePaths (edges retained haar slice frame readback depend separate)
open ActualU1GaugeContinuityU01 (gaugeDensity_continuous)
variable {l p k : ℕ} [NeZero l] [NeZero p]
    (σ : Site p → Equiv.Perm (Fin 4)) (odd : l = 2*(l/2)+1)
    (F : Config (l*p) → Fin k → Slot (l*p) → ℂ)
    (b : ∀ j i, Measurable (fun A => F A j i))
variable (A : Config (l*p)) (t : edges σ l → SU2) (v : retained (edges σ l) → SU2)
open TreePaths (fill reduced)

def signed (A : Config (l*p)) := (gaugeDensity β A : ℂ)*fieldWord A m k (F A)

def moved (w : (edges σ l → SU2) × (retained (edges σ l) → SU2)) :=
  fun i => groupMatrix (l*p) 4 (depend σ l w.1) *ᵥ F (restore σ l w) i

def reading (w : (edges σ l → SU2) × (retained (edges σ l) → SU2)) :=
  let A := slice (edges σ l) w.2
  (gaugeDensity β A : ℂ) * fieldWord A m k (moved σ F w)

include b in
theorem signed_measurable : Measurable (signed β m F) :=
  (Complex.measurable_ofReal.comp (gaugeDensity_continuous _).measurable).mul (word_measurable _ b)

include odd in
theorem evaluate : reading β m σ F (t,v) = signed β m F (restore σ l (t,v)) := by
  have a : PatchGap.gauge (depend σ l t) (restore σ l (t,v)) = slice (edges σ l) v := by
    rw [← restore_frame σ odd]
    exact restored σ odd t v
  change (gaugeDensity β (slice (edges σ l) v) : ℂ) *
    fieldWord (slice (edges σ l) v) m k (fun i =>
      groupMatrix (l*p) 4 (depend σ l t) *ᵥ F (restore σ l (t,v)) i) = _
  rw [← a,density,word]
  rfl

include odd in
theorem point : reading β m σ F = signed β m F ∘ (coordinates σ odd).symm :=
  funext fun w => evaluate β m σ odd F w.1 w.2

end
end XuGap.WeightedTree
#print axioms XuGap.WeightedTree.signed
#print axioms XuGap.WeightedTree.moved
#print axioms XuGap.WeightedTree.reading
#print axioms XuGap.WeightedTree.signed_measurable
#print axioms XuGap.WeightedTree.evaluate
#print axioms XuGap.WeightedTree.point
