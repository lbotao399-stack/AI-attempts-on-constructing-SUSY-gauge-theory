import IndependentRatios.Weight

/-! Exact product for a selection joined to the insertion and a second selection disjoint from both. No factorization inside either selection is used. -/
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

include a ht hf p w in
theorem factor {s : Finset I} {S : Finset (Site m)} (x : contains π r loc s S)
    (h : depends s f) (e : Disjoint u v)
    (d : Disjoint (region π r loc u ∪ S) (region π r loc v)) :
    weight A O j β g loc f (u ∪ v) =
      weight A O j β g loc f u * weight A O j β g loc (fun _ => 1) v := by
  have ht' := (vacuum loc (j:=j) (β:=β) (g:=g) p).2
  have l := (price loc a ht u).1
  have b := (price loc a ht' v).1
  simp only [mul_one] at b
  have m := mul (arguments (A:=A) (O:=O) (j:=j) (β:=β) (g:=g) (u:=u) loc) h
  have w₀ := cross π loc w (union π loc (enclosed π loc) x) (enclosed π loc) d
  have k := law p w₀ m (arguments (β:=β) (g:=g) (A:=A) (O:=O) (j:=j) loc)
    ((measurable loc).mul hf) (measurable loc) l b
  unfold weight
  rw [separate loc e]
  simp only [mul_one]
  rw [← k.2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_right_comm _ _ _)

include a p w in
theorem plain (e : Disjoint u v) (d : Disjoint (region π r loc u) (region π r loc v)) :
    weight A O j β g loc (fun _ => 1) (u ∪ v) =
      weight A O j β g loc (fun _ => 1) u * weight A O j β g loc (fun _ => 1) v := by
  have ht' := (vacuum loc (j:=j) (β:=β) (g:=g) p).2
  exact factor π loc a measurable_const ht' p w (s:=∅) (S:=∅)
    (by simp [contains]) (by simp [depends]) e (by simpa using d)

end
end XuGap.IndependentRatios
#print axioms XuGap.IndependentRatios.factor
#print axioms XuGap.IndependentRatios.plain
