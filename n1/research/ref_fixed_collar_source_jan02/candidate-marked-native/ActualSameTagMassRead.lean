import ActualSameTagProjected
import YM.CF.Vp929.Stage.API
import YM.CF.Rush.Rill
/-! Exact measured same-charge real mass test using original q grid.
Native source candidate, no compiled receipt. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Tap.Charged
open Matrix Finset Fir Lattice Laurent Next.Free Bloch Lat Vault Fock Tulip SU Drapes Peaks Dial
open Tap Hake Urn
open scoped BigOperators Matrix Kronecker Classical Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
def pairOnSlot : Op Slot := (1:Op (Fin 1))⊗ₖ SU.Pair.pairing
def pairOnFiber : Pal := spinJ⊗ₖ pairOnSlot
lemma pairOnFiber_unitary : star pairOnFiber*pairOnFiber=1 :=by
  unfold pairOnFiber pairOnSlot
  rw [op_star_kron,op_kron_mul,spinJ_star,neg_mul,spinJ_sq,neg_neg,
    op_star_kron,op_kron_mul,star_one,mul_one,SU.Pair.pairing_star,
    SU.Pair.pairing_sq,Matrix.one_kronecker_one,Matrix.one_kronecker_one]
lemma pairOnFiber_real : pairOnFiber.map star=pairOnFiber:=by
  unfold pairOnFiber pairOnSlot
  rw [op_cc_kron,spinJ_real,op_cc_kron,cc_one]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SU.Pair.pairing]
lemma pairOnFiber_trans : pairOnFiberᵀ= -pairOnFiber:=by
  unfold pairOnFiber pairOnSlot
  rw [←kroneckerMap_transpose,←kroneckerMap_transpose,
    transpose_one,SU.Pair.pairing_trans]
  have hs:spinJᵀ= -spinJ:=by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spinJ]
  rw [hs,op_kron_neg]
lemma trace_grading: Matrix.trace grading=0:=by norm_num [grading,Matrix.trace,Fin.sum_univ_succ]
lemma trace_grading_gamma(i:Axis):Matrix.trace (grading*gammaOp i)=0:=by
  fin_cases i <;> norm_num [grading,gammaOp,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ]
lemma trace_bar (j:ℕ)(M:Male)(p:Momentum): Matrix.trace (bar j M.val p)=2:=by
  unfold bar
  rw [Matrix.trace_add,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,trace_grading]
  have h:Matrix.trace (grading*zen (skin j M.val p))=0:=by
    unfold zen
    simp_rw [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,trace_grading_gamma,mul_zero,sum_const_zero]
  rw [h]
  norm_num [Matrix.trace,Fin.sum_univ_succ]
lemma trace_boot (j:ℕ)(M:Male)(p:Momentum):Matrix.trace (boot j M p)=6:=by
  rw [show boot j M p=bar j M.val p⊗ₖ (1:Op Slot) from rfl,
      Matrix.trace_kronecker,trace_bar]
  norm_num [Matrix.trace,Slot]
-- Actual physical cooked projection, evaluated on a native momentum.
def cookedSame (j:ℕ)(M:Male)(b:Bool)(F:Momentum→Pal)(p:Momentum):Pal:=
    if b then (1-boot j M p)*F p*(1-boot j M (-p))ᵀ
    else (boot j M (-p))ᵀ*F p*boot j M p
def pairTemplate (j:ℕ)(M:Male)(b:Bool)(p:Momentum):Pal:=
    cookedSame j M b (fun _=>pairOnFiber) p
def measuredQ (q:ℝ)(η:Axis→Bool):Momentum:=fun i=>q*YM.CF.Py.Rate.signs (η i)
def massRead (j:ℕ)(M:Male)(q:ℝ)(T H:Momentum→Pal):ℝ:=
  (∑ η:Axis→Bool,
     ((Matrix.trace ((pairTemplate j M true (measuredQ q η))ᴴ*
         cookedSame j M true T (measuredQ q η))).re -
      (Matrix.trace ((pairTemplate j M false (measuredQ q η))ᴴ*
         cookedSame j M false H (measuredQ q η))).re)/12)/16

lemma pairOnFiber_sq : pairOnFiber*pairOnFiber= -1:=by
  unfold pairOnFiber pairOnSlot
  rw [op_kron_mul,spinJ_sq,op_kron_mul,mul_one,SU.Pair.pairing_sq,
      op_kron_neg,Matrix.one_kronecker_one,Matrix.one_kronecker_one]
lemma pairOnFiber_unitary' : pairOnFiber*star pairOnFiber=1:=by
  have h:star pairOnFiber= -pairOnFiber:=by
    rw [←Matrix.conjTranspose_eq_transpose_map_star,pairOnFiber_real,pairOnFiber_trans]
  rw [h,Matrix.mul_neg,pairOnFiber_sq,neg_neg]

/-- Actual physical projected template norm follows from a unitary J, the
native projector and its true paired symmetry, never from fitting a Gram. -/
lemma template_norm (j:ℕ)(M:Male)(p:Momentum)
    (hp:boot j M p*boot j M p=boot j M p)(hs:star (boot j M p)=boot j M p)
    (hj:boot j M p*pairOnFiber=pairOnFiber*(boot j M (-p))ᵀ):
    Matrix.trace ((pairTemplate j M true p)ᴴ*pairTemplate j M true p)=6 ∧
    Matrix.trace ((pairTemplate j M false p)ᴴ*pairTemplate j M false p)=6:=by
  let P:=boot j M p
  let Q:=1-P
  let J:=pairOnFiber
  have hQ:Q*Q=Q:=by unfold Q;rw [sub_mul,one_mul,mul_sub, mul_one,hp];abel
  have hQs:star Q=Q:=by unfold Q;rw [star_sub,star_one,hs]
  have hTJ:(boot j M (-p))ᵀ*J=J*P:=by
    have H:=congrArg (fun X:Pal=>J*X*J) hj
    change J*(P*J)*J=J*(J*(boot j M (-p))ᵀ)*J at H
    simp only [←Matrix.mul_assoc,pairOnFiber_sq,J,neg_mul,one_mul,Matrix.mul_neg,mul_one] at H
    exact neg_injective H.symm
  have hA:pairTemplate j M true p=Q*J:=by
    change Q*J*(1-(boot j M (-p))ᵀ)=Q*J
    have hQJ:Q*J=J*(1-(boot j M (-p))ᵀ):=by unfold Q;rw [sub_mul,mul_sub,one_mul,mul_one,hj]
    rw [←Matrix.mul_assoc,hQJ.symm,←Matrix.mul_assoc,hQ]
  have hB:pairTemplate j M false p=J*P:=by
    change (boot j M (-p))ᵀ*J*P=J*P
    rw [hTJ,Matrix.mul_assoc,hp]
  constructor
  · rw [hA,Matrix.conjTranspose_mul,show Qᴴ=Q from hQs,Matrix.mul_assoc,
      ←Matrix.mul_assoc Q Q J,hQ]
    rw [←Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,
      show J*Jᴴ=1 from pairOnFiber_unitary',Matrix.mul_one]
    unfold Q P
    rw [Matrix.trace_sub,trace_boot]
    norm_num [Matrix.trace,SpinIdx,Slot]
  · rw [hB,Matrix.conjTranspose_mul,show Pᴴ=P from hs,
      Matrix.mul_assoc,←Matrix.mul_assoc Jᴴ J P,
      show Jᴴ*J=1 from pairOnFiber_unitary,one_mul,hp]
    exact trace_boot j M p

lemma pair_at_actual_p (j:ℕ)(M:Male)(p:Momentum)
    (h:p∈baseCube)(hne:p≠0):
    boot j M p*pairOnFiber=pairOnFiber*(boot j M (-p))ᵀ:=by
  have hr:=base_subset_realCube zone_pos h
  have hbar:=Rush.barR j M.val true M.property hr hne
  have hs:star (bar j M.val (-p))=bar j M.val (-p):=
    (firm_bar j M.val M.property (realCube_neg hr)).2
  have hc:cc (bar j M.val (-p))=(bar j M.val (-p))ᵀ:=by
    ext i k
    have H:=Matrix.ext_iff.mp hs k i
    simpa [Matrix.star_apply] using H
  change (bar j M.val p⊗ₖ (1:Op Slot))*(spinJ⊗ₖ pairOnSlot)=
    (spinJ⊗ₖ pairOnSlot)*(bar j M.val (-p)⊗ₖ (1:Op Slot))ᵀ
  rw [←kroneckerMap_transpose,transpose_one,op_kron_mul,op_kron_mul,one_mul,mul_one,hbar,hc]

lemma template_norm_actual (j:ℕ)(M:Male)(p:Momentum)
    (hp:p∈baseCube)(hne:p≠0):
    Matrix.trace ((pairTemplate j M true p)ᴴ*pairTemplate j M true p)=6 ∧
    Matrix.trace ((pairTemplate j M false p)ᴴ*pairTemplate j M false p)=6:=by
  obtain ⟨hP,hS⟩:=firm_bar j M.val M.property (base_subset_realCube zone_pos hp)
  apply template_norm j M p
  · simp only [boot,op_kron_mul,hP,mul_one]
  · simp only [boot,op_star_kron,hS,star_one]
  · exact pair_at_actual_p j M p hp hne

lemma template_measure (j:ℕ)(M:Male)(q:ℝ)
    (normT:∀ η:Axis→Bool, Matrix.trace ((pairTemplate j M true (measuredQ q η))ᴴ*
      pairTemplate j M true (measuredQ q η))=6)
    (normH:∀ η:Axis→Bool, Matrix.trace ((pairTemplate j M false (measuredQ q η))ᴴ*
      pairTemplate j M false (measuredQ q η))=6):
    massRead j M q (fun _=>pairOnFiber) (fun _=>-pairOnFiber)=1:=by
  unfold massRead
  have hh(p:Momentum):cookedSame j M false (fun _=>-pairOnFiber) p=
      -pairTemplate j M false p:=by
    simp [cookedSame,pairTemplate,Matrix.mul_neg,Matrix.neg_mul]
  simp_rw [show ∀ p,cookedSame j M true (fun _=>pairOnFiber) p=pairTemplate j M true p from fun _=>rfl,
    hh,Matrix.mul_neg,Matrix.trace_neg,normH,normT]
  norm_num [Axis,Fintype.card_fun]

lemma measuredQ_admitted(q:ℝ)(hq:0<q)(hsmall:q≤1)(η:Axis→Bool):
    measuredQ q η∈baseCube ∧ measuredQ q η≠0:=by
  constructor
  · constructor
    · funext i
      simp [measuredQ,YM.CF.Py.Rate.signs]
    · intro i
      have hh:q≤Real.pi:=hsmall.trans (by linarith [Real.pi_gt_three])
      cases h:η i <;> simp [measuredQ,YM.CF.Py.Rate.signs,h,abs_of_pos hq,hh]
  · intro h
    have H:=congrFun h (0:Axis)
    cases k:η 0 <;> simp [measuredQ,YM.CF.Py.Rate.signs,k,hq.ne'] at H

lemma template_measure_actual (j:ℕ)(M:Male)(q:ℝ)(hq:0<q)(hsmall:q≤1):
    massRead j M q (fun _=>pairOnFiber) (fun _=>-pairOnFiber)=1:=by
  apply template_measure j M q
  · intro η
    obtain ⟨hp,hne⟩:=measuredQ_admitted q hq hsmall η
    exact (template_norm_actual j M _ hp hne).1
  · intro η
    obtain ⟨hp,hne⟩:=measuredQ_admitted q hq hsmall η
    exact (template_norm_actual j M _ hp hne).2
end YM.CF.Tap.Charged
