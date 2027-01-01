import PrimitiveRatios.Incident

/-! The primitive comparison asks only for coarse and fine field values, seed membership and tree membership. It imposes no equality on policies or fitted rows. -/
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
open Step17Source.Occupied.Marked
open LocalRatios (Slice Admits)
open ActualSelectedGramWindowBinding851
variable [Fintype H] {ι ι' L : Type} {d₀ v : ℝ}
    (p₀ : Slice a₀ G cut δ σ r₀ ι) (p₁ : Slice a₀ G cut δ σ r₀ ι')
    {A : Finset (ActualNativeFaceSelectorBall851.Site m)}
    (loc : L ↪ Coordinate (l*m)) (q : RatioLabel (Coordinate (l*m)) L)

def Fields (p₀ : Slice a₀ G cut δ σ r₀ ι) (p₁ : Slice a₀ G cut δ σ r₀ ι')
    (A : Finset (ActualNativeFaceSelectorBall851.Site m)) :=
  (∀ z ∈ A, z ∈ p₀.seeds ↔ z ∈ p₁.seeds) ∧
  (∀ e : Link m, anchor e.1 ∈ A → anchor (advance e.1 e.2) ∈ A → p₀.V e = p₁.V e) ∧
  ∀ e : Link (l*m), OccupiedCover.parent l m (AxialCopies.center l) (anchor e.1) ∈ A →
    OccupiedCover.parent l m (AxialCopies.center l) (anchor (advance e.1 e.2)) ∈ A →
    (e ∈ p₀.tree ↔ e ∈ p₁.tree) ∧ p₀.A e = p₁.A e

omit [Fintype H] [Fintype S] [Fintype T] in
theorem expand {x y : ActualNativeFaceSelectorBall851.Site m}
    (h : x ∈ RatioSupport.support (PhysicalWindows.cell l m (AxialCopies.center l)) 15 r loc q)
    (d : nativeSupDist x y ≤ 5*r) :
    y ∈ RatioSupport.support (PhysicalWindows.cell l m (AxialCopies.center l)) 20 r loc q := by
  obtain ⟨z,hz,e⟩ := OccupiedCover.mem_region.mp h
  exact OccupiedCover.mem_region.mpr ⟨z,hz,
    ((OccupiedCover.distance_add _ _ _).trans (Nat.add_le_add e d)).trans (by omega)⟩

omit [Fintype H] [Fintype S] [Fintype T] in
theorem inside {x : ActualNativeFaceSelectorBall851.Site m}
    (h : x ∈ RatioSupport.support (PhysicalWindows.cell l m (AxialCopies.center l)) 15 r loc q) :
    x ∈ RatioSupport.support (PhysicalWindows.cell l m (AxialCopies.center l)) 20 r loc q :=
  expand loc q h (by simp [OccupiedCover.distance_self])

omit [Fintype H] [Fintype S] [Fintype T] in
theorem coarse (a : Coordinate (l*m))
    (f : Fields p₀ p₁ (RatioSupport.support (PhysicalWindows.cell l m (AxialCopies.center l)) 20 r loc q))
    (h : PhysicalWindows.cell l m (AxialCopies.center l) a ∈
      RatioSupport.support (PhysicalWindows.cell l m (AxialCopies.center l)) 15 r loc q) :
    Within p₀.V p₁.V (cell l m (AxialCopies.center l) a.1.1) (5*r-1) := by
  intro b hb
  apply f.2.1
  · apply expand loc q h
    rw [SourceWeights.dist,AxialCopies.cell_at] at hb
    exact_mod_cast (show (↑(nativeSupDist (PhysicalWindows.cell l m (AxialCopies.center l) a)
      (anchor b.1)):ℝ) ≤ 5*r from hb.trans (sub_le_self _ zero_le_one))
  apply expand loc q h
  rw [SourceWeights.dist,AxialCopies.cell_at] at hb
  refine (OccupiedCover.distance_add _ (anchor b.1) _).trans (Nat.add_le_add (le_refl _) (PatchGap.one_step _ _) |>.trans ?_)
  exact_mod_cast (le_sub_iff_add_le.mp hb)

omit [Fintype H] in
theorem offset (hr : 5 ≤ r) (a : Coordinate (l*m))
    (w : Within p₀.V p₁.V (cell l m (AxialCopies.center l) a.1.1) (5*r-1))
    (e : p₀.A a.1 = p₁.A a.1) :
    p₀.table.offset a = p₁.table.offset a := by
  have c := origin w (by linarith [show (5:ℝ) ≤ r by exact_mod_cast hr]) a.1.2
  simp only [Slice.table,Slice.offset,copied,e,c]

end
end XuGap.PrimitiveRatios
#print axioms XuGap.PrimitiveRatios.Fields
#print axioms XuGap.PrimitiveRatios.expand
#print axioms XuGap.PrimitiveRatios.inside
#print axioms XuGap.PrimitiveRatios.coarse
#print axioms XuGap.PrimitiveRatios.offset
