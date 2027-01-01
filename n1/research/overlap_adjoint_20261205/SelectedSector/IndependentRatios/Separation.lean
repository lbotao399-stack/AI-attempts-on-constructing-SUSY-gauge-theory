import IndependentRatios.Factor

/-! Vacuum and inserted activities have the multiplicative structure for decomposition by connected components. Every label makes at least one physical read. -/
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
variable (a : All A O j β g loc K)
    {f : (I → ℝ) → ℂ} (hf : Measurable f)
    (ht : MemLp f (4/3) (originalGaussianMeasure944 (actualWindow (actualSymCovariance A O) loc)⁻¹))
    (p : (actualWindow (actualSymCovariance A O) loc).PosDef)
    (w : LocalRatios.Range π r (actualSymCovariance A O))

def Separated {L X : Type} [DecidableEq X] (A : L → Finset X)
    (S : Finset X) (f b : Finset L → ℂ) : Prop :=
  ∀ u v, Disjoint u v → Disjoint (u.biUnion A ∪ S) (v.biUnion A) → f (u ∪ v) = f u * b v

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
theorem occupied (q : RatioLabel G I) : (support π 20 r loc q).Nonempty := by
  have e : loc (RatioSupport.start q) ∈ ratioFullReads loc q := by
    rw [RatioSupport.decompose]
    exact List.mem_cons_self
  exact ⟨_,RatioSupport.at_read π loc e (by simp [OccupiedCover.distance_self] :
    nativeSupDist (π (loc (RatioSupport.start q))) (π (loc (RatioSupport.start q))) ≤ 20*r)⟩

include a ht hf p w in
theorem inserted {s : Finset I} {S : Finset (Site m)} (x : contains π r loc s S)
    (h : depends s f) :
    Separated (support π 20 r loc) S (weight A O j β g loc f) (weight A O j β g loc (fun _ => 1)) :=
  fun _ _ => factor π loc a hf ht p w x h

include a p w in
theorem empty :
    Separated (support π 20 r loc) ∅ (weight A O j β g loc (fun _ => 1))
      (weight A O j β g loc (fun _ => 1)) := by
  intro u v e d
  rw [Finset.union_empty] at d
  exact plain π loc a p w e d

end
end XuGap.IndependentRatios
#print axioms XuGap.IndependentRatios.Separated
#print axioms XuGap.IndependentRatios.occupied
#print axioms XuGap.IndependentRatios.inserted
#print axioms XuGap.IndependentRatios.empty
