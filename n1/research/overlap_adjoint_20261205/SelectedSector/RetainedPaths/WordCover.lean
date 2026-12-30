import RetainedPaths.Located
import RetainedPaths.ScaledWord

/-! Combine the two chains over the occurrence set. Their paid exponent includes every inspected link and all nonzero targets, with one common chain system fixed before the field is chosen. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativePathEdit948 ActualNativeCanonicalLiftPath851 ActualNativeGroupedPathPrice851
  ActualCanonicalCovariantProduct851 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m : ℕ} [NeZero m] {Ω : Type} {α χ : ℝ} {b : ℕ}
  {U : Ω → Config m} {x y : Site m}
variable {Y : Type} {n k : ℕ} {X : Fin n → Site m} {Z : Y → Site m}
    {A : Paths Ω α (Fin n) Y} {C : Paths Ω α (Fin n) (Fin n)}
    {i : Fin n}

variable [LinearOrder Y] {τ : ∀ i, label A C k i} {D : Fin n → chains m}

def covers (X : Fin n → Site m) (b : ℕ) (D : Fin n → chains m) (x : Site m) :=
  ∃ i, (D i).hits b (X i) x

def expense (χ : ℝ) (D : Fin n → chains m) (τ : ∀ i, label A C k i) :=
  Real.exp (χ*(∑ i, ((D i).size:ℝ)) + ∑ i, remainder A C k (τ i))

def footprints (U : Ω → Config m) (X : Fin n → Site m) (Z : Y → Site m)
    (b : ℕ) (χ : ℝ) (τ : ∀ i, label A C k i) (D : Fin n → chains m) : Prop :=
  ∀ i, located U X Z b χ (τ i) (D i)

theorem cover_exists (ha : 0 ≤ α) (hb : 0 < b) (hc : 0 ≤ χ) (h : 8*χ ≤ α*b)
    (hk : (k:ℝ)+1 ≤ α*b) (o : routes U X Z A) (p : routes U X X C)
    (τ : ∀ i, label A C k i) : ∃ D, footprints U X Z b χ τ D :=
  Classical.axiomOfChoice (fun i => locate ha hb hc h hk o p (τ i))

theorem footprints.charge (a : footprints U X Z b χ τ D) :
    expense χ D τ ≤ weight A C k χ τ := by
  rw [expense,Finset.mul_sum,← Finset.sum_add_distrib,Real.exp_sum,weight]
  exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun i _ => (a i).paid)

theorem footprints.disjoint (a : footprints U X Z b χ τ D) (i j : Fin n)
    (e : ∀ y, (D i).hits b (X i) y → ¬(D j).hits b (X j) y) (u v : Ω) :
    pairRead A C k u i j (τ i) (τ j) = 0 ∧
    (∀ y, openRead A C k u i y (τ i) = 0 ∨ openRead A C k v j y (τ j) = 0) := by
  constructor
  · by_contra hn
    exact e (X j) ((a i).partner u j _ hn) ((D j).root _ _)
  · intro y
    by_contra! hn
    exact e (Z y) ((a i).target u y hn.1) ((a j).target v y hn.2)

variable [Fintype Y]

theorem footprints.read (a : footprints U X Z b χ τ D)
    (u v : Ω) (e : ∀ l : Link m, covers X b D l.1 → U u l = U v l) (h : ℝ) (y : Finset Y) :
    scaled A C k h τ u y = scaled A C k h τ v y := by
  have same (i : Fin n) : (D i).same b (X i) U u v := fun l hl => e l ⟨i,hl⟩
  have op : pickOpen (openRead A C k u) τ = pickOpen (openRead A C k v) τ :=
    funext fun i => funext ((a i).opened u v (same i))
  have pr : pickPair (pairRead A C k u) τ = pickPair (pairRead A C k v) τ :=
    funext fun i => funext fun j => (a i).paired u v (same i) j (τ j)
  rw [scaled,scaled,retained,retained,slotTable,slotTable,op,pr]

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.covers
#print axioms XuGap.RetainedPaths.expense
#print axioms XuGap.RetainedPaths.footprints
#print axioms XuGap.RetainedPaths.cover_exists
#print axioms XuGap.RetainedPaths.footprints.charge
#print axioms XuGap.RetainedPaths.footprints.disjoint
#print axioms XuGap.RetainedPaths.footprints.read
