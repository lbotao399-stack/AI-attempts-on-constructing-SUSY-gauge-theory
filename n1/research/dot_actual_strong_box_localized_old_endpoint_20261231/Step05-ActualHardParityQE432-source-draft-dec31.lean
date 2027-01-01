import ActualHardTwoParityCellSymbol432
import Mathlib.Tactic

/-! Literal hard tile/interpolation Q_r E_r=I by longitudinal
parity count, all r in actual four-axis exterior source. No p
regularity, no extra hard-volume factor. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def ActualHardTileParity432 {r:ℕ}(I:HistFace r):Type:=
  {ε:HardResidue//∀i:Fin 4,i∉I.val→ε i=0}

noncomputable def actualHardTileParityEquiv432 {r:ℕ}(I:HistFace r):
    ActualHardTileParity432 I≃(↥I.val→Fin 2) where
  toFun ε i:=ε.val i.val
  invFun f:=⟨fun i=>if hi:i∈I.val then f ⟨i,hi⟩ else 0,by
    intro i hi;simp [hi]⟩
  left_inv :=by
    intro ε
    apply Subtype.ext
    funext i
    by_cases hi:i∈I.val
    · simp [hi]
    · simp [hi,ε.property i hi]
  right_inv :=by intro f;funext i;simp

theorem actualHardTileParityCard432 {r:ℕ}(I:HistFace r):
    Fintype.card (ActualHardTileParity432 I)=2^r:=by
  classical
  rw [Fintype.card_congr (actualHardTileParityEquiv432 I),Fintype.card_fun]
  simp [I.property]

theorem actualHardEFaceTileEntry432 {r:ℕ}(I:HistFace r)(p:HistMomentum)
    (ε:HardResidue)(h:∀i:Fin 4,i∉I.val→ε i=0):
    hardEFace r p (ε,I) I=(2:ℂ)⁻¹^r:=by
  unfold hardEFace
  simp only [if_pos rfl]
  have hprod:(∏i:Fin 4,if i∈I.val ∨ ε i=0 then (1:ℂ)
    else (1+Complex.exp (Complex.I*p i))/2)=1:=by
    apply Finset.prod_eq_one
    intro i _
    by_cases hi:i∈I.val
    · simp [hi]
    · simp [hi,h i hi]
  rw [hprod,mul_one]

theorem actualHardQEFace432 (r:ℕ)(p:HistMomentum):
    hardQFace r*hardEFace r p=1:=by
  classical
  ext I J
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases hij:I=J
  · subst J
    simp only [Matrix.one_apply,if_pos rfl]
    calc
      _=∑ε:HardResidue,if (∀i:Fin 4,i∉I.val→ε i=0) then (2:ℂ)⁻¹^r else 0:=by
        apply Finset.sum_congr rfl
        intro ε _
        rw [Finset.sum_eq_single I]
        · by_cases he:∀i:Fin 4,i∉I.val→ε i=0
          · simp [hardQFace,he,actualHardEFaceTileEntry432 I p ε he]
          · simp [hardQFace,he]
        · intro J _ hJ
          simp [hardQFace,hJ,Ne.symm hJ]
        · simp
      _=∑_ε:ActualHardTileParity432 I,(2:ℂ)⁻¹^r:=by
        symm
        rw [←Finset.sum_subtype]
        simp [ActualHardTileParity432,Finset.sum_filter]
      _=1:=by
        rw [Finset.sum_const,Finset.card_univ,actualHardTileParityCard432]
        rw [nsmul_eq_mul]
        push_cast
        rw [←mul_pow]
        norm_num
  · rw [Matrix.one_apply_ne _ _ hij]
    apply Finset.sum_eq_zero
    intro ε _
    apply Finset.sum_eq_zero
    intro K _
    by_cases hK:K=I
    · subst K
      simp [hardEFace,hij]
    · simp [hardQFace,hK,Ne.symm hK]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardQEFace432
