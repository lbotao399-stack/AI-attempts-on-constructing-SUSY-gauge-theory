import ActualOldFittedChronologicalRightReadQuarter432
import ActualOldColumnLowerResidualOrderedInverse432
import ActualOldSameFittedOrderedMeanFields432

/-! Direct actual one-map release using the complete Eq8 source
and the literal original ordered transport. The ordered product
in Columns (7) IS 𝓛; Short/One-renormalization uses 𝓛⁻¹, not
another copy of the inverse-step product. Its inverse commutes
by uniqueness. -/
noncomputable section
open LatticeGap LatticeDag LatticeDag.Symmetry LatticeCharacter Recon.Quarter
open LatticeDag.Ordered LatticeDag.OneMap OrderedIndex
namespace WeightTurn
variable (W:ActualOldFittedInducedColumnCoordinates432)
variable (d i N:ℕ)

def actualOldCoordQuarterMap432 :
    (Fin (W.n d)→ℂ)→ₗ[ℂ](Fin (W.n d)→ℂ) where
  toFun:=actualOldCoordQuarter432 W d
  map_add' x y:=by funext k;simp [actualOldCoordQuarter432,mul_add]
  map_smul' c x:=by funext k;simp [actualOldCoordQuarter432,mul_comm,mul_assoc,mul_left_comm]

theorem actualOldFittedInverseTransportQuarter432
    (L:List ((Fin (W.n d)→ℂ)≃ₗ[ℂ](Fin (W.n d)→ℂ)))(c:ℂ)
    (M:(Fin (W.n d)→ℂ)≃ₗ[ℂ](Fin (W.n d)→ℂ))
    (hM:∀x,M x=c • actualOldOrderedColumnInverse432 L x)
    (hStep:∀S∈L,∀x,S (actualOldCoordQuarter432 W d x)=
       actualOldCoordQuarter432 W d (S x))
    (hTransport:∀x,W.transport d i N x=M.symm x)
    (x:Fin (W.n d)→ℂ):
    W.transport d i N (actualOldCoordQuarter432 W d x)=
      actualOldCoordQuarter432 W d (W.transport d i N x):=by
  have hq:∀v,M (actualOldCoordQuarterMap432 W d v)=
      actualOldCoordQuarterMap432 W d (M v):=by
    intro v
    rw [hM,hM]
    exact actualOldScaledOrderedColumnInverseQuarter432 L c
      (actualOldCoordQuarterMap432 W d) hStep v
  rw [hTransport,hTransport]
  exact actualOldColumnInverseQuarter432 M (actualOldCoordQuarterMap432 W d) hq x

end WeightTurn
