import GoT.Core
import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology

namespace GoT

/-- The coefficients of the short-distance expansion do not depend on the expansion and obey the product
rule for charges and derivatives, up to a power of the distance.
[MG Descent §2, "center derivatives, adjoints and charge variations preserve the error"] -/
def Stmt.ExpansionCompatible : Prop := ∀ T : Theory, Core T → ∀ (n m : ℕ), ∀ V ∈ T.dim n, ∀ W ∈ T.dim m,
  ∀ S : T.ShortDistance n m,
  (∀ S' : T.ShortDistance n m, T.Negligible fun x y => S.D x y V W - S'.D x y V W) ∧
  (∀ (S₁ : T.ShortDistance (n + 1) m) (S₂ : T.ShortDistance n (m + 1)) (α : Fin 2),
    (T.Negligible fun x y => T.δ α (S.D x y V W) -
      S₁.D x y (T.δ α V) W - S₂.D x y (T.par V) (T.δ α W)) ∧
    T.Negligible fun x y => T.δb α (S.D x y V W) -
      S₁.D x y (T.δb α V) W - S₂.D x y (T.par V) (T.δb α W)) ∧
  ∀ (S₁ : T.ShortDistance (n + 2) m) (S₂ : T.ShortDistance n (m + 2)) (μ : Fin 4),
    T.Negligible fun x y => T.der μ (S.D x y V W) -
      S₁.D x y (T.der μ V) W - S₂.D x y V (T.der μ W)

end GoT
