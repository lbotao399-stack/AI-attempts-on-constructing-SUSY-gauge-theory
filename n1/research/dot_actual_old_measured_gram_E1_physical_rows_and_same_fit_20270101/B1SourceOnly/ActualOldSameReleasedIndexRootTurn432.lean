import ActualOldSameReleasedChronologicalPriceTurn432
import IndexRoot.Inputs

/-! The same original complete chronological one-map receiver.
No new fitting matrix or read action is provided. Every finite
A,D,P and 𝓛 must be the genuinely registered original source;
the exact hRead and hTransport identify their numerical maps ONLY on the original
released region. Outside, finite coordinate slots are unused by switched;
no actual inactive-stage source or inverse fit is required. The exact order of release is still fixed before a subsequence.
The conclusion is literally the field type IndexRoot.TurnData.turn
for the same selected o and notes.G at current main 5d593432.
Other TurnData fields are not supplied by this theorem. -/
noncomputable section
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry LatticeCharacter Recon.Quarter
open LatticeDag.Ordered LatticeDag.OneMap OrderedIndex
namespace WeightTurn

variable (W:ActualOldFittedInducedColumnCoordinates432)
variable {lift:Label→ₗ[ℂ]Raw}(b:Lift lift)(Pgm:Programme)
variable {m:ℕ→ℕ→ℕ→ℕ}
local notation "C" d => (Fin (W.n d)→ℂ)
local notation "A" d i N => (Fin (m d i N)→ℂ)

theorem actualOldSameReleasedIndexRootTurn432
    (i₀:ℕ→ℕ)(N₀:ℕ→ℕ→ℕ)
    (P:∀d i N,A d i N→ₗ[ℂ](Fin (W.readings d)→ℂ))
    (D:∀d i N,C d→ₗ[ℂ]A d i N)
    (raw:∀d i N,Label→ₗ[ℂ]A d i N)
    (Q:∀d i N,A d i N→ₗ[ℂ]A d i N)
    (hB:∀d i N,actualOldFittedRegion432 i₀ N₀ d i N→∀x,W.B d i N x=P d i N (D d i N x))
    (hA:∀d i N,actualOldFittedRegion432 i₀ N₀ d i N→∀v,W.A d i N v=P d i N (raw d i N v))
    (hKernel:∀d i N,actualOldFittedRegion432 i₀ N₀ d i N→∀x,P d i N x=0→P d i N (Q d i N x)=0)
    (hD:∀d i N,actualOldFittedRegion432 i₀ N₀ d i N→∀x,D d i N (actualOldCoordQuarter432 W d x)=Q d i N (D d i N x))
    (hRaw:∀d i N,actualOldFittedRegion432 i₀ N₀ d i N→∀v,raw d i N (lQuarter v)=Q d i N (raw d i N v))
    (steps:∀d i N,List (C d≃ₗ[ℂ]C d))
    (c:ℕ→ℕ→ℕ→ℂ)
    (L:∀d i N,C d≃ₗ[ℂ]C d)
    (hL:∀d i N,actualOldFittedRegion432 i₀ N₀ d i N→∀v,L d i N v=c d i N • actualOldOrderedColumnInverse432 (steps d i N) v)
    (hStep:∀d i N,actualOldFittedRegion432 i₀ N₀ d i N→∀S,S∈steps d i N→∀v,S (actualOldCoordQuarter432 W d v)=
      actualOldCoordQuarter432 W d (S v))
    (hTransport:∀d i N,actualOldFittedRegion432 i₀ N₀ d i N→∀v,W.transport d i N v=(L d i N).symm v)
    (K:ℕ→ℕ)(B D0:ℕ→ℝ)
    (hB0:∀d,1≤B d)(hD0:∀d,0≤D0 d)
    (hLength:∀d i N,actualOldFittedRegion432 i₀ N₀ d i N→(steps d i N).length≤K d)
    (hc:∀d i N,actualOldFittedRegion432 i₀ N₀ d i N→c d i N≠0)
    (hcBound:∀d i N,actualOldFittedRegion432 i₀ N₀ d i N→‖(c d i N)⁻¹‖≤D0 d)
    (hStepBound:∀d i N,actualOldFittedRegion432 i₀ N₀ d i N→
      ∀S∈steps d i N,∀v:C d,∀a:ℝ,0≤a→(∀j,‖v j‖≤a)→∀j,‖S v j‖≤B d*a)
    (hFit:∀d v,PureWeight d v→∃C0:ℝ,0≤C0∧
      ∀i N,actualOldFittedRegion432 i₀ N₀ d i N→∀j,‖(W.B d i N).symm (W.A d i N v) j‖≤C0)
    (hMirror:mirrorActive (actualOldFittedRegion432 i₀ N₀) (actualOldFittedColumns432 W lift))
    (R:Renormalization Pgm.tr)
    (z:ℕ→ℕ→Label→Test→ℂ)
    (notes:LatticeDag.BoundsSplit.Notes Pgm.tr):
    ∃o:Ordered.Fields Pgm,
      fam o.R0=combine (switched (actualOldFittedRegion432 i₀ N₀)
        (actualOldFittedColumns432 W lift) lift) ∧
      o.z0=meanO (atZero o.R0) ∧
      Covariant o.R0 ∧ Aligned o.R0 ∧ NullTwist.exteriorTest o.R0 notes.G:=by
  obtain ⟨o,he,hm,hcov,ha,ht⟩:=actualOldSameReleasedChronologicalPriceTurn432 W b Pgm i₀ N₀
    P D raw Q hB hA hKernel hD hRaw steps c L hL hStep hTransport
    K B D0 hB0 hD0 hLength hc hcBound hStepBound hFit hMirror R z notes.G
  exact ⟨o,he,hm,hcov,ha,IndexRoot.exterior_of_aligned ha notes.G⟩

end WeightTurn
