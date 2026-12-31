import OriginalActualSelectedComplementCap432

namespace ActualU08RosterHeightCap432
open scoped Matrix BigOperators ComplexOrder
open Matrix Equiv MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open Overlap.SeaMass.GroupedCharge U08Rect OriginalActualPairedGram432
noncomputable section
variable {n:ℕ} {k r:ℕ}

/-- Exact pair partner on the literal original U01 physical Slot; the
same spinJ appears in originalPairedRows, no substitute spectral sign. -/
def physicalPartnerRows (F:Matrix (Fin r) (Slot n) ℂ):Matrix (PIndex r) (Slot n) ℂ:=
  fun p x=>if p.2 then ∑ y:Slot n, star (F p.1 y)*(liftSpin spinJ:Op n) y x else F p.1 x

/-- The exact actual paired basis intertwining law is the conjugate of the
quaternionic basis relation V J=J_phys conj V. Therefore a physical spin-J
partner read in that same basis is exactly the spectral doubled-row partner. -/
theorem actualPhysicalPartnerBasis (F:Matrix (Fin r) (Slot n) ℂ)
    (V:Matrix (Slot n) (PIndex k) ℂ)
    (hV:(liftSpin spinJ:Op n)*V=V.map star*Jstd k):
    physicalPartnerRows F*V=physicalDoubledRows (F*V):=by
  classical
  ext ⟨i,b⟩ ⟨j,c⟩
  cases b
  · simp [physicalPartnerRows,physicalDoubledRows,Matrix.mul_apply]
  · have he:(physicalPartnerRows F*V) (i,true) (j,c)=
        ((F.map star)*(liftSpin spinJ:Op n)*V) i (j,c):=by
      simp [Matrix.mul_apply,physicalPartnerRows]
    rw [he,Matrix.mul_assoc,hV,←Matrix.mul_assoc]
    have hstar:(F.map star)*V.map star=(F*V).map star:=by
      symm
      exact Matrix.map_mul (L:=F) (M:=V) (f:=starRingEnd ℂ)
    rw [hstar]
    cases c <;> simp [physicalDoubledRows,Jstd,Paper.pairing,Matrix.mul_apply,Fintype.sum_prod_type]

/-- Selected physical row Gram with a paired spectral weight agrees with the
same physical spin-J row read and V diagonal(weight) V*; source compiler
can later specialize this actual operator to |K|^2 on its literal chiral block. -/
theorem actualPhysicalPartnerWeightedGram (F:Matrix (Fin r) (Slot n) ℂ)
    (V:Matrix (Slot n) (PIndex k) ℂ)
    (hV:(liftSpin spinJ:Op n)*V=V.map star*Jstd k)(w:Fin k→ℝ):
    weightedGram ((physicalDoubledRows (F*V))ᴴ) w=
      physicalPartnerRows F*(V*samePairDiagonal w*Vᴴ)*(physicalPartnerRows F)ᴴ:=by
  unfold weightedGram
  rw [Matrix.conjTranspose_conjTranspose,←actualPhysicalPartnerBasis F V hV,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end
end ActualU08RosterHeightCap432
#print axioms ActualU08RosterHeightCap432.actualPhysicalPartnerBasis
#print axioms ActualU08RosterHeightCap432.actualPhysicalPartnerWeightedGram
