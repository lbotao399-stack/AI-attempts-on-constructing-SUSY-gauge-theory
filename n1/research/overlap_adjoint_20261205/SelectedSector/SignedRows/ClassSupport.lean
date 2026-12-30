import SignedRows.LayerRadius
import SignedRows.RoutedMatrices
import SignedRows.KeyLayers

/-! Disjoint physical balls have neither a nonzero contraction in the selected class nor any common nonzero open image. The scaled coefficient only sees the union of these balls. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativePathEdit948 ActualNativeCanonicalLiftPath851 ActualNativeGroupedPathPrice851
  ActualCanonicalCovariantProduct851 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m : ℕ} [NeZero m]
variable {Ω K Y : Type} {α h : ℝ} {U : Ω → Config m}
  {X : K → Site m} {Z : Y → Site m} {A : Paths Ω α K Y} {C : Paths Ω α K K}
  {n : ℕ} (key : Fin n ↪ K) (τ : Fin n → ℕ)
  (o : routes U X Z A) (c : routes U X X C) (ha : 0 ≤ α)

def separated (α : ℝ) (X : K → Site m) (i j : Fin n) :=
  ∀ y, inLayer α (X (key i)) (τ i) y → ¬ inLayer α (X (key j)) (τ j) y

theorem inLayer_self (α : ℝ) (x : Site m) (k : ℕ) : inLayer α x k x := by
  have d : nativeSupDist (anchor x) (anchor x) = 0 :=
    Nat.eq_zero_of_le_zero (route_radius x [])
  rw [inLayer,d,Nat.cast_zero,mul_zero]
  positivity

include c ha in
theorem no_pair (u : Ω) (i j : Fin n) (e : separated key τ α X i j) :
    pairClass (layerPair (restrictPair C key) u) τ i j = 0 := by
  rw [pairClass]
  split
  · by_contra h
    exact e (X (key j)) ((c _ _).layer_end ha _ u h) (inLayer_self _ _ _)
  · rfl

include o ha in
theorem no_collision (u v : Ω) (i j : Fin n) (e : separated key τ α X i j) (y : Y) :
    openClass (layerOpen (restrictOpen A key) u) τ i y = 0 ∨
    openClass (layerOpen (restrictOpen A key) v) τ j y = 0 := by
  by_contra! b
  exact e (Z y) ((o _ _).layer_end ha _ u b.1) ((o _ _).layer_end ha _ v b.2)

variable [Fintype Y] [LinearOrder Y]

include o c ha in
theorem word_local (u v : Ω)
    (e : ∀ i (l : Link m), inLayer α (X (key i)) (τ i) l.1 → U u l = U v l)
    (y : Finset Y) :
    wordLayer A C key u τ h y = wordLayer A C key v τ h y := by
  have a : openClass (layerOpen (restrictOpen A key) u) τ =
      openClass (layerOpen (restrictOpen A key) v) τ :=
    funext fun i => funext fun j => (o (key i) j).layer_local ha _ u v (e i)
  have b : pairClass (layerPair (restrictPair C key) u) τ =
      pairClass (layerPair (restrictPair C key) v) τ := by
    funext i j
    rw [pairClass, pairClass]
    split
    · exact (c (key i) (key j)).layer_local ha _ u v (e i)
    · rfl
  rw [wordLayer,wordLayer,scaledLayer,scaledLayer,layerTable,layerTable,a,b]

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.separated
#print axioms XuGap.SignedRows.inLayer_self
#print axioms XuGap.SignedRows.no_pair
#print axioms XuGap.SignedRows.no_collision
#print axioms XuGap.SignedRows.word_local
