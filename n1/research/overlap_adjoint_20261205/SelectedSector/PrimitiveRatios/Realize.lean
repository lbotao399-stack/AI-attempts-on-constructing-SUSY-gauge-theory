import PrimitiveRatios.Fields

/-! The twenty-radius union determines each original ratio coefficient and every entry of its endpoint covariance rows from fields, flags and trees on that union. -/
namespace XuGap.PrimitiveRatios
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open PatchGap (Plaquette oriented coord)
open AxialCopies (cell copied)
open PhysicalWindows (Coordinate)
open SourceWeights (Lift Row Output Proper Source block acts)
open scoped Matrix.Norms.Operator
variable {l m n cut r : ℕ} [NeZero l] [NeZero m] [NeZero n]
    {U V : Config n} {x y : Site n} {a b ρ Z δ σ : ℝ}
open SourceWeights (Kernels Costs faceSite bondSite inspect)
open AxialCopies (Geometry Terms Bonds Squares Admitted entries)
open PatchGap (Bond potential rows)
variable {S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
variable {H : Type} {a₀ : Geometry H l m S T J K I} {G : Kernels H l m}
  {i : H} {M B F C R : ℕ} {e : Link (l*m)} {p : Plaquette (l*m)} {d : Link m}
  {X Y : Config m} {k r₀ t : ℝ} {h : H} {s : Finset (Bond S T I)}
  {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
  (sq : Squares a₀ M) (g : Costs a₀ G cut ρ Z)
  (ad : Admitted a₀ (G.actual cut δ σ X) X seeds h F C R B s t δ r₀ k)
  (bs : Bonds a₀ F C R s) (hδ : 0 < δ) (hσ : 0 < σ)
variable (hr : 5 ≤ r) (hc : cut ≤ r) (hi : inspect δ σ ≤ r) (hm : 2*(M+1)+B ≤ r)
open Step17Source.Occupied.Marked
open LocalRatios (Slice Admits)
open ActualSelectedGramWindowBinding851
variable [Fintype H] {ι ι' L : Type} {d₀ v : ℝ}
    (p₀ : Slice a₀ G cut δ σ r₀ ι) (p₁ : Slice a₀ G cut δ σ r₀ ι')
    {A : Finset (ActualNativeFaceSelectorBall851.Site m)}
    (loc : L ↪ Coordinate (l*m)) (q : RatioLabel (Coordinate (l*m)) L)
variable {h' : H} (u : Admits p₀ h F C R B s t k d₀ v)
  (w : Admits p₁ h' F C R B s t k d₀ v)
  (le : r₀ ≤ r)

omit [Fintype H] in
include u bs sq hδ hσ g hr hc hi hm in
theorem realize
    (f : Fields p₀ p₁ (RatioSupport.support (PhysicalWindows.cell l m (AxialCopies.center l)) 20 r loc q)) :
    LocalRatios.Local p₀.table p₁.table
      (RatioSupport.support (PhysicalWindows.cell l m (AxialCopies.center l)) 15 r loc q) := by
  refine ⟨fun z hz => f.1 z (inside loc q hz),?_⟩
  intro a ha
  have v₀ := coarse p₀ p₁ loc q a f ha
  obtain ⟨b,e⟩ := f.2.2 a.1 (inside loc q ha)
    (expand loc q ha ((OccupiedCover.span_link (l:=a.1) _).trans (by omega)))
  exact ⟨b,offset p₀ p₁ hr a v₀ e,
    incident sq g u.selected bs hδ hσ hr hc hi hm a v₀⟩

include u w bs sq hδ hσ g hr hc hi hm le in
theorem physical {hp : 0 ≤ (r:ℝ)}
    (f : Fields p₀ p₁ (RatioSupport.support (PhysicalWindows.cell l m (AxialCopies.center l)) 20 r loc q)) :
    LocalRatios.Preserved (PhysicalWindows.roster l m r hp)
      (fullSelectedGram p₀.W p₀.literal) (fullSelectedGram p₁.W p₁.literal)
      (fullSelectedSource p₀.W p₀.literal) (fullSelectedSource p₁.W p₁.literal) loc q :=
  LocalRatios.actual p₀ p₁ u w bs sq hm loc q le
    (realize sq g bs hδ hσ hr hc hi hm p₀ p₁ loc q u f)

end
end XuGap.PrimitiveRatios
#print axioms XuGap.PrimitiveRatios.realize
#print axioms XuGap.PrimitiveRatios.physical
