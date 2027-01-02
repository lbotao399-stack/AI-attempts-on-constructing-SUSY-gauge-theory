import IndependentRatios.Endpoints

/-! The whole twenty-radius region about any selected endpoint lies in the component. This includes the anchor itself and all sites in its covariance range. -/
namespace XuGap.IndependentRatios
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open ActualPrincipalGramSpectral851 (actualWindow)
open ActualNativeFaceSelectorBall851 (Site nativeSupDist)
open RatioSupport (support)
open MayerSeries (All term charge)
open scoped ENNReal Classical
variable {G I : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {m r : ℕ} [NeZero m] (π : G → Site m) (loc : I ↪ G)
  {A : Matrix G G ℝ} {O : NativeWindowRoster G} {j : G → ℝ} {β : ℂ} {g K : ℝ}
  {u v : Finset (RatioLabel G I)}

def region (π : G → Site m) (r : ℕ) (loc : I ↪ G) (u : Finset (RatioLabel G I)) :=
  u.biUnion (support π 20 r loc)

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
theorem read {q : RatioLabel G I} {i : I} (hi : i ∈ ratioEndpoints q) :
    loc i ∈ ratioFullReads loc q := by
  cases q <;> simp only [ratioEndpoints,List.mem_cons,List.not_mem_nil,or_false] at hi
  · subst i; simp [ratioFullReads]
  rcases hi with rfl|rfl <;> simp [ratioFullReads]

def contains (π : G → Site m) (r : ℕ) (loc : I ↪ G) (s : Finset I) (S : Finset (Site m)) :=
  ∀ i ∈ s, ∀ y, nativeSupDist (π (loc i)) y ≤ r → y ∈ S

omit [Fintype G] [DecidableEq G] [Fintype I] in
theorem enclosed : contains π r loc (endpoints u) (region π r loc u) := by
  intro i hi y e
  obtain ⟨q,hq,h⟩ := endpoint.mp hi
  exact Finset.mem_biUnion.mpr ⟨q,hq,
    RatioSupport.at_read π loc (read loc h) (Nat.le_trans e (by omega))⟩

omit [Fintype G] [DecidableEq G] [Fintype I] in
theorem union {s t : Finset I} {S T : Finset (Site m)}
    (x : contains π r loc s S) (y : contains π r loc t T) :
    contains π r loc (s ∪ t) (S ∪ T) := by
  intro i h z e
  rcases Finset.mem_union.mp h with a|a
  · exact Finset.mem_union_left _ (x i a z e)
  exact Finset.mem_union_right _ (y i a z e)

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
theorem cross {s t : Finset I} {S T : Finset (Site m)} {C : Matrix G G ℝ}
    (w : LocalRatios.Range π r C) (x : contains π r loc s S)
    (y : contains π r loc t T) (d : Disjoint S T) :
    ∀ i ∈ s, ∀ j ∈ t, actualWindow C loc i j = 0 := by
  intro i hi j hj
  apply w (loc i) (loc j)
  intro h
  exact Finset.disjoint_left.mp d (x i hi _ h)
    (y j hj _ (by simp [OccupiedCover.distance_self]))

end
end XuGap.IndependentRatios
#print axioms XuGap.IndependentRatios.region
#print axioms XuGap.IndependentRatios.read
#print axioms XuGap.IndependentRatios.contains
#print axioms XuGap.IndependentRatios.enclosed
#print axioms XuGap.IndependentRatios.union
#print axioms XuGap.IndependentRatios.cross
