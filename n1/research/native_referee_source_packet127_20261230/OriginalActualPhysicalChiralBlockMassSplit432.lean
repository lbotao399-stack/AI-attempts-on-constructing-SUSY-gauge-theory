import OriginalActualPairedDensityMassBinding432
import Mathlib.Logic.Equiv.Prod

namespace ActualU08RosterHeightCap432
open scoped Matrix BigOperators ComplexOrder
open Matrix Equiv
open XuGap.ActualFiniteSU2OverlapU01
open Overlap.SeaMass.GroupedCharge OriginalActualPairedGram432
noncomputable section
variable {n:ℕ}[NeZero n]{k p q:ℕ}

def mergePhysicalRows (Fp:Matrix (Fin p) (Slot n) ℂ)(Fm:Matrix (Fin q) (Slot n) ℂ):
    Matrix (Fin (p+q)) (Slot n) ℂ:=
  fun i x=>Sum.elim (fun j=>Fp j x) (fun j=>Fm j x) (finSumFinEquiv.symm i)

def pairedSumOrder (p q:ℕ):PIndex (p+q)≃(PIndex p ⊕ PIndex q):=
  (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumProdDistrib _ _ _)

omit [NeZero n] in
theorem actualMergedPartner_left (Fp:Matrix (Fin p) (Slot n) ℂ)(Fm:Matrix (Fin q) (Slot n) ℂ)
    (i:PIndex p)(x:Slot n):
    physicalPartnerRows (mergePhysicalRows Fp Fm) ((pairedSumOrder p q).symm (Sum.inl i)) x=
      physicalPartnerRows Fp i x:=by
  rcases i with ⟨i,b⟩
  cases b <;> simp [physicalPartnerRows,mergePhysicalRows,pairedSumOrder]

omit [NeZero n] in
theorem actualMergedPartner_right (Fp:Matrix (Fin p) (Slot n) ℂ)(Fm:Matrix (Fin q) (Slot n) ℂ)
    (i:PIndex q)(x:Slot n):
    physicalPartnerRows (mergePhysicalRows Fp Fm) ((pairedSumOrder p q).symm (Sum.inr i)) x=
      physicalPartnerRows Fm i x:=by
  rcases i with ⟨i,b⟩
  cases b <;> simp [physicalPartnerRows,mergePhysicalRows,pairedSumOrder]

def actualPhysicalK2Gram {r:ℕ}(U:Config n)(m:ℝ)(F:Matrix (Fin r) (Slot n) ℂ):QMat r:=
  physicalPartnerRows F*((actualEffectiveK U m)ᴴ*actualEffectiveK U m)*(physicalPartnerRows F)ᴴ

theorem actualPhysicalK2GramProperties {r:ℕ}(U:Config n)(m:ℝ)(F:Matrix (Fin r) (Slot n) ℂ)
    (V:Matrix (Slot n) (PIndex k) ℂ)
    (hV:(liftSpin spinJ:Op n)*V=V.map star*Jstd k)(w:Fin k→ℝ)(hw:∀i,0≤w i)
    (hK:(actualEffectiveK U m)ᴴ*actualEffectiveK U m=V*samePairDiagonal w*Vᴴ):
    (actualPhysicalK2Gram U m F).PosSemidef∧qTransform (actualPhysicalK2Gram U m F)=actualPhysicalK2Gram U m F:=by
  unfold actualPhysicalK2Gram
  rw [hK,←actualPhysicalPartnerWeightedGram F V hV w]
  exact ⟨actualWeightedGramPSD _ _ hw,actualWeightedGramQuaternion _ _ hw
    (actualQRectAdjoint _ (actualPhysicalDoubledRows_rect _))⟩

/-- Literal chirality split of the physical mixed selected row Gram:
cross terms are zero by the original chirality of K†K, while the diagonal
blocks are precisely the two same-type physical row families. -/
theorem actualPhysicalK2GramBlock (U:Config n)(m:ℝ)
    (Fp:Matrix (Fin p) (Slot n) ℂ)(Fm:Matrix (Fin q) (Slot n) ℂ)
    (hp:physicalPartnerRows Fp*chir=physicalPartnerRows Fp)
    (hm:physicalPartnerRows Fm*chir= -physicalPartnerRows Fm)
    (hc:(chir:Op n)*((actualEffectiveK U m)ᴴ*actualEffectiveK U m)=
      ((actualEffectiveK U m)ᴴ*actualEffectiveK U m)*chir):
    (actualPhysicalK2Gram U m (mergePhysicalRows Fp Fm)).submatrix
      (pairedSumOrder p q).symm (pairedSumOrder p q).symm=
      Matrix.fromBlocks (actualPhysicalK2Gram U m Fp) 0 0 (actualPhysicalK2Gram U m Fm):=by
  have hcross:=actualPhysicalChiralCrossZero Fp Fm ((actualEffectiveK U m)ᴴ*actualEffectiveK U m) hp hm actualPhysicalChir_hermitian hc
  have hcross':physicalPartnerRows Fm*((actualEffectiveK U m)ᴴ*actualEffectiveK U m)*(physicalPartnerRows Fp)ᴴ=0:=by
    have hh:=congrArg (fun X:Matrix (PIndex p) (PIndex q) ℂ=>Xᴴ) hcross
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero,Matrix.mul_assoc] using hh
  unfold actualPhysicalK2Gram
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · simp [Matrix.mul_apply,actualMergedPartner_left,Matrix.conjTranspose_apply]
  · simp only [Matrix.submatrix_apply,Matrix.fromBlocks_apply₁₂]
    simpa [Matrix.mul_apply,actualMergedPartner_left,actualMergedPartner_right,Matrix.conjTranspose_apply] using
      congrArg (fun X:Matrix (PIndex p) (PIndex q) ℂ=>X i j) hcross
  · simp only [Matrix.submatrix_apply,Matrix.fromBlocks_apply₂₁]
    simpa [Matrix.mul_apply,actualMergedPartner_left,actualMergedPartner_right,Matrix.conjTranspose_apply] using
      congrArg (fun X:Matrix (PIndex q) (PIndex p) ℂ=>X i j) hcross'
  · simp [Matrix.mul_apply,actualMergedPartner_right,Matrix.conjTranspose_apply]

/-- The complete nonnegative paired Pf of the actual mixed selected row
Gram splits as the product of the two actual same-type paired Gram Pf's.
Uses the physical chirality split and actual complete positive spectral
basis; determinant squares are ordinary finite identities, no divided
zero Pf or independent probability. -/
theorem actualPhysicalK2GramPairedSplit (U:Config n)(m:ℝ)
    (Fp:Matrix (Fin p) (Slot n) ℂ)(Fm:Matrix (Fin q) (Slot n) ℂ)
    (hp:physicalPartnerRows Fp*chir=physicalPartnerRows Fp)
    (hm:physicalPartnerRows Fm*chir= -physicalPartnerRows Fm)
    (hc:(chir:Op n)*((actualEffectiveK U m)ᴴ*actualEffectiveK U m)=
      ((actualEffectiveK U m)ᴴ*actualEffectiveK U m)*chir)
    (V:Matrix (Slot n) (PIndex k) ℂ)
    (hV:(liftSpin spinJ:Op n)*V=V.map star*Jstd k)(w:Fin k→ℝ)(hw:∀i,0≤w i)
    (hK:(actualEffectiveK U m)ᴴ*actualEffectiveK U m=V*samePairDiagonal w*Vᴴ):
    pairedPf (actualPhysicalK2Gram U m (mergePhysicalRows Fp Fm)*Jstd (p+q))=
      pairedPf (actualPhysicalK2Gram U m Fp*Jstd p)*pairedPf (actualPhysicalK2Gram U m Fm*Jstd q):=by
  let G:=actualPhysicalK2Gram U m (mergePhysicalRows Fp Fm)
  let Gp:=actualPhysicalK2Gram U m Fp
  let Gm:=actualPhysicalK2Gram U m Fm
  have hG:=actualPhysicalK2GramProperties U m (mergePhysicalRows Fp Fm) V hV w hw hK
  have hGp:=actualPhysicalK2GramProperties U m Fp V hV w hw hK
  have hGm:=actualPhysicalK2GramProperties U m Fm V hV w hw hK
  have hd:G.det=Gp.det*Gm.det:=by
    rw [←Matrix.det_submatrix_equiv_self (pairedSumOrder p q).symm G]
    rw [actualPhysicalK2GramBlock U m Fp Fm hp hm hc,Matrix.det_fromBlocks_zero₂₁]
  change pairedPf (G*Jstd (p+q))=pairedPf (Gp*Jstd p)*pairedPf (Gm*Jstd q)
  have h0:=actualHermitianPairedGramNonneg G hG.1 hG.2
  have h1:=mul_nonneg (actualHermitianPairedGramNonneg Gp hGp.1 hGp.2)
    (actualHermitianPairedGramNonneg Gm hGm.1 hGm.2)
  have hsq:(pairedPf (G*Jstd (p+q)))^2=(pairedPf (Gp*Jstd p)*pairedPf (Gm*Jstd q))^2:=by
    rw [actualHermitianPairedGramSquare G hG.1 hG.2,mul_pow,
      actualHermitianPairedGramSquare Gp hGp.1 hGp.2,actualHermitianPairedGramSquare Gm hGm.1 hGm.2,hd]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
  · exact h
  · have hz:pairedPf (G*Jstd (p+q))=0:=le_antisymm (h ▸ neg_nonpos.mpr h1) h0
    rw [hz] at h⊢
    exact (neg_eq_zero.mp h.symm).symm

end
end ActualU08RosterHeightCap432
#print axioms ActualU08RosterHeightCap432.actualPhysicalK2GramBlock
#print axioms ActualU08RosterHeightCap432.actualPhysicalK2GramPairedSplit
