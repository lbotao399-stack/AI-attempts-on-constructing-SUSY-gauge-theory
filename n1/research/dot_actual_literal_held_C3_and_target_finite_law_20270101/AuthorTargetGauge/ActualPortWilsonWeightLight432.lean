import ActualPortNativeLightGaugePlaquette432

/-! Exact Wilson Boltzmann normalization on the same original oriented
faces, after transport to the literal target's defining matrices. The
positive configuration-independent factor cancels in normalized values.
The arbitrary target cutoff product is retained explicitly. -/
namespace Paper
open YM YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 800000

def actualPortFaceIndexEquiv432 (N:ℕ+) :
    YM.Lattice.Face (ZMod N.val) ≃ {p:Site N×Fin 4×Fin 4 // p.2.1<p.2.2} where
  toFun p:=⟨(p.1,p.2.val.1,p.2.val.2),p.2.property⟩
  invFun p:=(p.val.1,⟨(p.val.2.1,p.val.2.2),p.property⟩)
  left_inv p:=by rcases p with ⟨x,⟨⟨i,j⟩,h⟩⟩;rfl
  right_inv p:=by rcases p with ⟨⟨x,i,j⟩,h⟩;rfl

def actualPortTargetWilsonWeight432 {N:ℕ+}(β:ℝ)(c:TargetMatrixSU2→ℝ)(U:TargetNativeGaugeField N):ℝ :=
  ∏ p:Site N×Fin 4×Fin 4, if p.2.1<p.2.2 then
    Real.exp (β/2*(actualPortTargetPlaquette432 U p.1 p.2.1 p.2.2).val.trace.re)*
      c (actualPortTargetPlaquette432 U p.1 p.2.1 p.2.2) else 1

theorem actualPortTargetWilsonFaces432 {N:ℕ+}(β:ℝ)(c:TargetMatrixSU2→ℝ)(U:TargetNativeGaugeField N):
    actualPortTargetWilsonWeight432 β c U=
      ∏ p:YM.Lattice.Face (ZMod N.val),
       Real.exp (β/2*(actualPortTargetPlaquette432 U p.1 p.2.val.1 p.2.val.2).val.trace.re)*
        c (actualPortTargetPlaquette432 U p.1 p.2.val.1 p.2.val.2) := by
  classical
  let f:Site N×Fin 4×Fin 4→ℝ:=fun p=>Real.exp (β/2*(actualPortTargetPlaquette432 U p.1 p.2.1 p.2.2).val.trace.re)*c (actualPortTargetPlaquette432 U p.1 p.2.1 p.2.2)
  change (∏ p,if p.2.1<p.2.2 then f p else 1)=_
  rw [←Finset.prod_filter,←Finset.prod_subtype_eq_prod_filter]
  rw [Finset.subtype_univ]
  exact (Fintype.prod_equiv (actualPortFaceIndexEquiv432 N)
    (fun p:YM.Lattice.Face (ZMod N.val)=>f (p.1,p.2.val.1,p.2.val.2))
    (fun p:{p:Site N×Fin 4×Fin 4 // p.2.1<p.2.2}=>f p.val) (fun p=>rfl)).symm

theorem actualPortNativeWilsonWeight432 {N:ℕ+}(β:ℝ)(c:TargetMatrixSU2→ℝ)
    (U:YM.Wilson.Config YM.CF.SU.group N):
    actualPortTargetWilsonWeight432 β c (actualPortNativeGaugeField432 U)=
      Real.exp (β*(Fintype.card (YM.Lattice.Face (ZMod N.val)):ℝ))*
      YM.Wilson.bare β U*
      (∏ p:YM.Lattice.Face (ZMod N.val),c (actualPortSU2MatrixEquiv432 (YM.Lattice.faceValue U p))) := by
  classical
  rw [actualPortTargetWilsonFaces432]
  have h:∀p:YM.Lattice.Face (ZMod N.val),
      Real.exp (β/2*(actualPortTargetPlaquette432 (actualPortNativeGaugeField432 U) p.1 p.2.val.1 p.2.val.2).val.trace.re)=
        Real.exp β*Real.exp (-β*YM.CF.SU.group.price (YM.Lattice.faceValue U p)) := by
    intro p
    rw [←actualPortNativeLightFaceTrace432 U p,←Real.exp_add]
    congr 1
    unfold Gauge.price Gauge.repDim
    change β/2*(YM.CF.SU.group.mat (YM.Lattice.faceValue U p)).trace.re=
      β + -β*(1-(YM.CF.SU.group.mat (YM.Lattice.faceValue U p)).trace.re/2)
    ring
  have hcut:∀p:YM.Lattice.Face (ZMod N.val),
      actualPortTargetPlaquette432 (actualPortNativeGaugeField432 U) p.1 p.2.val.1 p.2.val.2=
        actualPortSU2MatrixEquiv432 (YM.Lattice.faceValue U p):=
    fun p=>(actualPortNativeLightPlaquette432 U p.1 p.2.val.1 p.2.val.2).symm
  simp_rw [h,hcut,Finset.prod_mul_distrib]
  rw [← Real.exp_sum,←Real.exp_sum]
  unfold YM.Wilson.bare YM.Wilson.energy
  rw [← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [mul_comm (Fintype.card _ :ℝ) β]
end
end Paper
#print axioms Paper.actualPortTargetWilsonFaces432
#print axioms Paper.actualPortNativeWilsonWeight432
