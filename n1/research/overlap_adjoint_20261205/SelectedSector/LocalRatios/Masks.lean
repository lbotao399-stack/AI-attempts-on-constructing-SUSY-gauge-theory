import LocalRatios.Table

/-! Fifteen radii cover three for the analytic windows, one for row incidence, ten for the seed test and one endpoint step. -/
namespace XuGap.LocalRatios
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
open ActualFiniteSU2OverlapU01 (Link Config advance)
open PhysicalWindows (Coordinate possible activeSet held keep parents liveLinks cell)
open ActualSelectedGramWindowBinding851 Sprint19
open Step17Source.Occupied.Marked
variable {l m r : ℕ} [NeZero l] [NeZero m] {I J F : Type}
    {o : Index} {r₀ : ℝ} {read : F → Finset (Link (l*m))}
    {a b : Coordinate (l*m)} {U : Finset (Site m)}
variable (x : Table I o r₀ read) (y : Table J o r₀ read)
  (u : Local x y U) (hr : 0 < r) (le : r₀ ≤ r)

include u le in
theorem masks (h : actualSiteBall (1+10*r) (cell l m o a) ⊆ U) :
    (a ∈ x.W.active ↔ a ∈ y.W.active) ∧
    (a.1 ∈ PhysicalWindows.frozen l m o x.seeds x.tree r₀ ↔
      a.1 ∈ PhysicalWindows.frozen l m o y.seeds y.tree r₀) ∧ x.offset a = y.offset a := by
  obtain ⟨q,b,_⟩ := u.2 a (h (center _ _))
  have w := decision o (a:=a) le (fun z p => u.1 z (h (in_ball.mpr p))) q
  rw [x.mask,y.mask]
  simp only [activeSet,Finset.mem_product,Finset.mem_univ,and_true]
  exact ⟨w.1,w.2,b⟩

theorem expand (h : actualSiteBall (15*r) (cell l m o a) ⊆ U) (hr : 0 < r)
    (v : near (cell l m o) (r+(r+r)) a b) {c : Coordinate (l*m)} (w : near (cell l m o) r b c) :
    actualSiteBall (1+10*r) (cell l m o c) ⊆ U := by
  intro z hz
  apply h
  apply in_ball.mpr
  have k := in_ball.mp hz
  have f := (distance_add _ _ z).trans (Nat.add_le_add (plus _ v w) k)
  exact f.trans (by omega)

variable (d : Width (cell l m o) r read) [Fintype F]

include u hr le d in
theorem values (h : actualSiteBall (15*r) (cell l m o a) ⊆ U)
    (v : near (cell l m o) (r+(r+r)) a b) :
    (∀ c, fullSelectedGram x.W x.rows b c = fullSelectedGram y.W y.rows b c) ∧
    fullSelectedSource x.W x.rows b = fullSelectedSource y.W y.rows b := by
  have msk := fun c p => masks x y u le (expand h hr v (c:=c) p)
  have own := u.2 b (expand h hr v (same _ _ _) (center _ _))
  have i : Incident x.rows y.rows read b :=
    frozen _ x.stencil y.stencil d own.2.2 (fun c p => (msk c p).2)
  exact ⟨gram _ x.possible y.possible d i (fun c p => (msk c p).1),
    source _ x.possible y.possible d i (fun c p => (msk c p).1)⟩

end
end XuGap.LocalRatios
#print axioms XuGap.LocalRatios.masks
#print axioms XuGap.LocalRatios.expand
#print axioms XuGap.LocalRatios.values
