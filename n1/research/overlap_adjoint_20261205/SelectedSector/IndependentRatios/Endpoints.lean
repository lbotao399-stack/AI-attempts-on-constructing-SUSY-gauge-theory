import IndependentRatios.Law

/-! Arguments of a finite ratio product form a set, while repeated endpoints remain in each exponent and hence retain their powers. -/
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

def endpoints (u : Finset (RatioLabel G I)) : Finset I :=
  u.biUnion fun q => (ratioEndpoints q).toFinset

omit [Fintype G] [DecidableEq G] [Fintype I] in
theorem endpoint {i : I} : i ∈ endpoints u ↔ ∃ q ∈ u, i ∈ ratioEndpoints q := by
  simp [endpoints]

omit [Fintype I] in
theorem arguments : depends (endpoints u) (term A O j β g loc u) := by
  intro x y h
  unfold term
  refine Finset.prod_congr rfl fun q hq => ?_
  have e : ((ratioEndpoints q).map fun i => (x i:ℂ)) =
      ((ratioEndpoints q).map fun i => (y i:ℂ)) :=
    List.map_congr_left fun i hi => congrArg Complex.ofReal (h i (endpoint.mpr ⟨q,hq,hi⟩))
  rw [ratioExponent,ratioExponent,e]

omit [Fintype I] [DecidableEq I] in
theorem measurable : Measurable (term A O j β g loc u) := by
  unfold term
  apply Finset.measurable_prod
  intro q _
  cases q <;> simp only [ratioExponent,ratioEndpoints,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil] <;> fun_prop

omit [Fintype I] [DecidableEq I] in
theorem separate (d : Disjoint u v) :
    term A O j β g loc (u ∪ v) =
      fun z => term A O j β g loc u z * term A O j β g loc v z := by
  funext z
  exact Finset.prod_union d

end
end XuGap.IndependentRatios
#print axioms XuGap.IndependentRatios.endpoints
#print axioms XuGap.IndependentRatios.endpoint
#print axioms XuGap.IndependentRatios.arguments
#print axioms XuGap.IndependentRatios.measurable
#print axioms XuGap.IndependentRatios.separate
