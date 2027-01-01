import ActualOldFittedInverseTransportQuarter432

/-! The same original complete chronological one-map receiver.
No new fitting matrix or read action is provided. Every finite
A,D,P and 𝓛 must be the genuinely registered original source;
the exact hRead and hTransport identify their numerical maps ONLY on the original
released region. Outside, finite coordinate slots are unused by switched;
no actual inactive-stage source or inverse fit is required. The exact order of release is still fixed before a subsequence. -/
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

theorem actualOldSameReleasedChronologicalFittedMeanTurn432
    (i₀:ℕ→ℕ)(N₀:ℕ→ℕ→ℕ)
    (hCoord:∀d V,PureWeight d V→∃K:ℝ,0≤K∧
      ∀i N,actualOldFittedRegion432 i₀ N₀ d i N→∀k,‖actualOldFittedHalfCoordinate432 W d i N V k‖≤K)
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
    (hMirror:mirrorActive (actualOldFittedRegion432 i₀ N₀) (actualOldFittedColumns432 W lift))
    (R:Renormalization Pgm.tr)
    (z:ℕ→ℕ→Label→Test→ℂ)
    (G:Set Label):
    ∃o:Ordered.Fields Pgm,
      fam o.R0=combine (switched (actualOldFittedRegion432 i₀ N₀)
        (actualOldFittedColumns432 W lift) lift) ∧
      o.z0=meanO (atZero o.R0) ∧
      Covariant o.R0 ∧ Aligned o.R0 ∧ NullTwist.exteriorTest o.R0 G:=by
  apply actualOldSameFittedOrderedMeanFields432 W b Pgm i₀ N₀ hCoord
  · intro d v hv i N hs
    exact actualOldFittedChronologicalRightReadQuarter432 W d i N
      (P d i N) (D d i N) (raw d i N) (Q d i N)
      (hB d i N hs) (hA d i N hs) (hKernel d i N hs) (hD d i N hs) (hRaw d i N hs) v
  · intro d v hv i N hs x
    exact actualOldFittedInverseTransportQuarter432 W d i N (steps d i N) (c d i N) (L d i N)
      (hL d i N hs) (hStep d i N hs) (hTransport d i N hs) x
  · exact hMirror
  · exact R
  · exact z

end WeightTurn
