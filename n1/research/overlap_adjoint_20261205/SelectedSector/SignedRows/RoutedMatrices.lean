import SignedRows.RouteProduct

/-! The two endpoint walks are preserved by the actual ordered matrix operations, with reversal under transposition and adjunction. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativePathEdit948 ActualNativeCanonicalLiftPath851 ActualNativeGroupedPathPrice851
  ActualCanonicalCovariantProduct851 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m : ℕ} [NeZero m]
variable {Ω I J K : Type} {α : ℝ} {U : Ω → Config m}
  {X : I → Site m} {Y : J → Site m} {Z : K → Site m}
  {A B : Paths Ω α I J} {C : Paths Ω α J K}

def routes (U : Ω → Config m) (X : I → Site m) (Y : J → Site m) (A : Paths Ω α I J) : Prop :=
  ∀ i j, routed U (X i) (Y j) (A.get i j)

theorem routes.mul [Fintype J] (a : routes U X Y A) (c : routes U Y Z C) :
    routes U X Z (A.mul C) :=
  fun i k => routed.collect (fun j => (a i j).concat (c j k)) (hasSum_fintype _).summable

theorem routes.scale (a : routes U X Y A) (z : ℂ) : routes U X Y (A.scale z) :=
  fun i j => (routed.constant _).concat (a i j)

theorem routes.add (a : routes U X Y A) (b : routes U X Y B) : routes U X Y (A.add B) :=
  fun i j => (a i j).combine (b i j)

theorem routes.transpose (a : routes U X Y A) : routes U Y X A.transpose :=
  fun j i => (a i j).reverse

theorem routes.adjoint (a : routes U X Y A) : routes U Y X A.adjoint :=
  fun j i => (a i j).reverse.conjugate

theorem routes.cols {D : Paths Ω α I K} (a : routes U X Y A) (b : routes U X Z D) :
    routes U X (Sum.elim Y Z) (A.cols D) := by
  rintro i (j|k)
  · exact a i j
  · exact b i k

theorem routes.rows {D : Paths Ω α K J} (a : routes U X Y A) (b : routes U Z Y D) :
    routes U (Sum.elim X Z) Y (A.rows D) :=
  (a.transpose.cols b.transpose).transpose

theorem routes.zero : routes U X Y (Paths.zero : Paths Ω α I J) :=
  fun _ _ => routed.empty

theorem routes.unit [DecidableEq I] : routes U X X (Paths.unit : Paths Ω α I I) := by
  intro i j
  by_cases h : i = j
  · subst j
    simp only [Paths.unit, if_true]
    exact routed.constant _
  simp only [Paths.unit, if_neg h]
  exact routed.empty

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.routes
#print axioms XuGap.SignedRows.routes.mul
#print axioms XuGap.SignedRows.routes.scale
#print axioms XuGap.SignedRows.routes.add
#print axioms XuGap.SignedRows.routes.transpose
#print axioms XuGap.SignedRows.routes.adjoint
#print axioms XuGap.SignedRows.routes.cols
#print axioms XuGap.SignedRows.routes.rows
#print axioms XuGap.SignedRows.routes.zero
#print axioms XuGap.SignedRows.routes.unit
