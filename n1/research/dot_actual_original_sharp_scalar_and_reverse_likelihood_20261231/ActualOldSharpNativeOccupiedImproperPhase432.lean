import ActualOldSharpNativeBareOccupiedBandSymmetry432

/-! Important actual source phase distinction: physical native
charge-preserving improper V uses i*Γγ(n); original occupied
particle-hole Rotation uses R_F=−iV, preserving J instead.
Band conjugation unchanged by this scalar phase. Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 ActualU2SpinReality ActualU2VacuumSign SeaTranslations
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def actualOldOccupiedImproperR432(g:Symmetry n):Op n:=
  (-Complex.I) • g.basis.V

theorem actualOldImproperPhysicalChirComm432(g:Symmetry n)
    (hCh:g.basis.actOp chir= -chir):
    g.basis.V*chir= -chir*g.basis.V:=by
  have h:=congrArg (fun A:Op n=>A*g.basis.V) hCh
  change (g.basis.V*chir*star g.basis.V)*g.basis.V=(-chir)*g.basis.V at h
  rwa [Matrix.mul_assoc,←Matrix.mul_assoc chir,Matrix.mul_assoc chir,
    g.basis.leftU,Matrix.mul_one] at h

theorem actualOldImproperPhysicalJSigned432(g:Symmetry n)
    (hCh:g.basis.actOp chir= -chir):
    g.basis.V*J*g.basis.Vᵀ= -J:=by
  let V:=g.basis.V
  let T:=star V
  have hc:V*chir= -chir*V:=actualOldImproperPhysicalChirComm432 g hCh
  have hc':chir*V=-(V*chir):=by rw [hc,neg_mul,neg_neg]
  have h:=g.compatible
  unfold PreservesCharge at h
  change Tᵀ*charge=charge*V at h
  rw [charge_eq,Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_mul,neg_inj] at h
  have hj:Tᵀ*J= -(J*V):=by
    have he:=congrArg (fun A:Op n=>A*chir) h
    rw [Matrix.mul_assoc,←Matrix.mul_assoc (J*chir),Matrix.mul_assoc J chir V,hc',
      Matrix.mul_neg,Matrix.neg_mul] at he
    simpa [Matrix.mul_assoc,←Matrix.mul_assoc J V chir,actual_chir_sq] using he
  have hV:J*Tᵀ*J=V:=by
    rw [Matrix.mul_assoc,hj,Matrix.mul_neg,←Matrix.mul_assoc,J_square,Matrix.neg_mul,
      Matrix.one_mul,neg_neg]
  have hv:V*J= -(J*Tᵀ):=by
    rw [←hV,Matrix.mul_assoc,J_square,Matrix.mul_neg,Matrix.mul_one]
  change V*J*Vᵀ=_
  rw [hv,Matrix.neg_mul,Matrix.mul_assoc,←Matrix.transpose_mul]
  change -(J*(g.basis.V*star g.basis.V)ᵀ)=_
  rw [g.basis.rightU,Matrix.transpose_one,Matrix.mul_one]

theorem actualOldOccupiedImproperJ432(g:Symmetry n)(hCh:g.basis.actOp chir= -chir):
    actualOldOccupiedImproperR432 g*J*(actualOldOccupiedImproperR432 g)ᵀ=J:=by
  unfold actualOldOccupiedImproperR432
  rw [Matrix.transpose_smul,smul_mul_assoc,mul_smul_comm,smul_smul,
    actualOldImproperPhysicalJSigned432 g hCh]
  simp [Complex.I_mul_I]

theorem actualOldOccupiedImproperAction432(g:Symmetry n)(A:Op n):
    actualOldOccupiedImproperR432 g*A*star (actualOldOccupiedImproperR432 g)=g.basis.actOp A:=by
  unfold actualOldOccupiedImproperR432
  rw [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
  simp [Complex.conj_I,Complex.I_mul_I,BasisMove.actOp]

theorem actualOldOccupiedImproperBandExchange432(g:Symmetry n)(hCh:g.basis.actOp chir= -chir)(U:Config n):
    actualOldOccupiedImproperR432 g*actualOldBareOccupiedProjection432 U*
      star (actualOldOccupiedImproperR432 g)=1-actualOldBareOccupiedProjection432 (g.move U):=by
  rw [actualOldOccupiedImproperAction432,actualOldBareOccupiedBandExchange432 g U hCh]

end
end XuGap
