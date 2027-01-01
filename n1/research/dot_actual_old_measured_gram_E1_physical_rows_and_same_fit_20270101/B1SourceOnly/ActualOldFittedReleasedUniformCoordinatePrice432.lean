import ActualOldFittedHalfCoordinateOriginalPrice432
import ActualOldSameReleasedChronologicalFittedMeanTurn432

/-! Discharge the uniform fixed-release coordinate-price field
with the literal original forward step bounds and actual Short
fitted-input bound. The fixed reference interval length is
bounded before any cutoff/period and all receipts apply ONLY
to released lattices. -/
noncomputable section
open scoped BigOperators
open LatticeGap LatticeDag LatticeDag.Symmetry LatticeCharacter Recon.Quarter
open LatticeDag.Ordered LatticeDag.OneMap OrderedIndex
namespace WeightTurn
variable (W:ActualOldFittedInducedColumnCoordinates432)
local notation "C" d => (Fin (W.n d)→ℂ)

theorem actualOldFittedReleasedUniformCoordinatePrice432
    (i₀:ℕ→ℕ)(N₀:ℕ→ℕ→ℕ)
    (steps:∀d i N,List (C d≃ₗ[ℂ]C d))
    (c:ℕ→ℕ→ℕ→ℂ)(L:∀d i N,C d≃ₗ[ℂ]C d)
    (hL:∀d i N,actualOldFittedRegion432 i₀ N₀ d i N→∀v,
      L d i N v=c d i N • actualOldOrderedColumnInverse432 (steps d i N) v)
    (hTransport:∀d i N,actualOldFittedRegion432 i₀ N₀ d i N→∀v,
      W.transport d i N v=(L d i N).symm v)
    (K:ℕ→ℕ)(B D:ℕ→ℝ)
    (hB:∀d,1≤B d)(hD:∀d,0≤D d)
    (hLength:∀d i N,actualOldFittedRegion432 i₀ N₀ d i N→(steps d i N).length≤K d)
    (hc:∀d i N,actualOldFittedRegion432 i₀ N₀ d i N→c d i N≠0)
    (hcBound:∀d i N,actualOldFittedRegion432 i₀ N₀ d i N→‖(c d i N)⁻¹‖≤D d)
    (hStep:∀d i N,actualOldFittedRegion432 i₀ N₀ d i N→
      ∀S∈steps d i N,∀v:C d,∀a:ℝ,0≤a→(∀j,‖v j‖≤a)→∀j,‖S v j‖≤B d*a)
    (hFit:∀d v,PureWeight d v→∃C0:ℝ,0≤C0∧
      ∀i N,actualOldFittedRegion432 i₀ N₀ d i N→∀j,‖(W.B d i N).symm (W.A d i N v) j‖≤C0):
    ∀d V,PureWeight d V→∃K0:ℝ,0≤K0∧
      ∀i N,actualOldFittedRegion432 i₀ N₀ d i N→∀k,‖actualOldFittedHalfCoordinate432 W d i N V k‖≤K0:=by
  intro d v hv
  obtain ⟨C0,hC0,hC⟩:=hFit d v hv
  have hB0:0≤B d:=(show 0≤(1:ℝ) by norm_num).trans (hB d)
  refine ⟨‖W.referenceInvFourth d‖*D d*B d^(K d)*C0,by positivity,?_⟩
  intro i N hs j
  have h:=actualOldFittedHalfCoordinateFromActualBounds432 W d i N v
    (steps d i N) (L d i N) (c d i N) (hc d i N hs)
    (hL d i N hs) (hTransport d i N hs) (B d) C0 hB0 hC0
    (hStep d i N hs) (hC i N hs) j
  refine h.trans ?_
  have hp:B d^(steps d i N).length≤B d^(K d):=
    pow_le_pow_right₀ (hB d) (hLength d i N hs)
  apply mul_le_mul_of_nonneg_right _ hC0
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (hcBound d i N hs) (norm_nonneg _)
  · exact hp
  · positivity
  · positivity

end WeightTurn
