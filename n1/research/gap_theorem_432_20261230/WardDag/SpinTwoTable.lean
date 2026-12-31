import GoT.Core
import GoT.Lib.Terms
import WardDag.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- **N2.** The opposite curl is `Q_1` of the top component of a field of undotted spin 2.
Depends: `OppositeCurl`, `AdjointAlgebra` (proved). SYM: `curl_exact` with **R2**, `rot_poly`, `rot_dim`,
`star_dim`, `dim_finite`.
Source: OA Curl, Theorem 1 (a), (c); MG Sector §1. Row 6 (`SpecialTensor`). -/
def Ward.SpinTwoTable : Prop := ∀ T : Theory, Core T → ∃ τ : (Fin 5 → ℂ) →ₗ[ℂ] T.L,
  (∀ x, τ x ∈ T.dim 8) ∧
  (∀ (A B : SL2) d, T.rot (A, B) (τ (mono 4 d)) = τ (mono 4 (A.1 *ᵥ d))) ∧
  T.HighU 4 (τ (mono 4 ![1, 0])) ∧ T.curlOpp = T.δ 0 (τ (mono 4 ![1, 0]))

end GoT
