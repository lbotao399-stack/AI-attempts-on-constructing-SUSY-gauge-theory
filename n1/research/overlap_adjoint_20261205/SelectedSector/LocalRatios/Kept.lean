import LocalRatios.Masks

/-! Local equality of all incident input data determines the exact coefficient, exponent and both Gaussian endpoint rows, on the original retained carriers. -/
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
variable (d : Width (cell l m o) r read) [Fintype F]
  {K : Type} (loc : K ↪ Coordinate (l*m)) (q : RatioLabel (Coordinate (l*m)) K)
open ActualPhysicalWindowResidual851 Matrix

def Preserved {G K : Type} [Fintype G] [DecidableEq G] (O : NativeWindowRoster G)
    (A A' : Matrix G G ℝ) (s s' : G → ℝ) (loc : K ↪ G) (q : RatioLabel G K) : Prop :=
  (∀ i ∈ ratioEndpoints q, ∀ j, actualSymCovariance A O (loc i) j =
    actualSymCovariance A' O (loc i) j) ∧
  ∀ β g, ratioCoefficient A O s β g loc q = ratioCoefficient A' O s' β g loc q ∧
    ratioPrice A O s β g loc q = ratioPrice A' O s' β g loc q ∧
    ∀ z, ratioExponent A O s β g loc z q = ratioExponent A' O s' β g loc z q

include u hr le d in
theorem preserves {hp : 0 ≤ (r:ℝ)}
    (sub : RatioSupport.support (cell l m o) 15 r loc q ⊆ U) :
    Preserved (PhysicalWindows.roster l m r hp)
      (fullSelectedGram x.W x.rows) (fullSelectedGram y.W y.rows)
      (fullSelectedSource x.W x.rows) (fullSelectedSource y.W y.rows) loc q := by
  have w : Windows (cell l m o) r (PhysicalWindows.roster l m r hp) :=
    fun _ _ => patch o hr
  have h (i) (hi : i ∈ ratioFullReads loc q) :
      actualSiteBall (15*r) (cell l m o i) ⊆ U :=
    fun _ hz => sub (RatioSupport.at_read _ _ hi (in_ball.mp hz))
  have e := fun i hi k hk => (values x y u hr le d (h i hi) (b:=k) hk).1
  refine ⟨fun i hi => endpoint _ w loc q i hi e,?_⟩
  intro β g
  have c := coefficient _ w (gram_range _ x.possible d) loc q e
    (fun i hi k hk => (values x y u hr le d (h i hi) (b:=k) (mono _ hk (by omega))).2) β g
  exact ⟨c,by rw [ratioPrice,ratioPrice,c],fun z => by rw [ratioExponent,ratioExponent,c]⟩

include u hr le d in
theorem kept {hp : 0 ≤ (r:ℝ)}
    (sub : RatioSupport.support (cell l m o) 15 r loc q ⊆ U) :
    Preserved (PhysicalWindows.roster l m r hp)
      (fullSelectedGram x.W (keep x.live read x.rows)) (fullSelectedGram y.W (keep y.live read y.rows))
      (fullSelectedSource x.W (keep x.live read x.rows)) (fullSelectedSource y.W (keep y.live read y.rows)) loc q := by
  rw [x.gram,y.gram,x.source,y.source]
  exact preserves x y u hr le d loc q sub

end
end XuGap.LocalRatios
#print axioms XuGap.LocalRatios.Preserved
#print axioms XuGap.LocalRatios.preserves
#print axioms XuGap.LocalRatios.kept
