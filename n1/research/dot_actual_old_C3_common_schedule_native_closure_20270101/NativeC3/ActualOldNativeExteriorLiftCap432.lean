import ActualOldNativeDivEntryCap432
import ActualHistoryExteriorLiftAnalyticClosure432

/-! Uniform quantitative actual finite exterior lift. Each
descending physical axis spends one dyadic width; exact same
coordinate evaluation, contract and removable division. No
history-depth loss or changed lift. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators

def actualOldNativeLiftWidth432(d:ℕ)(w:ℝ):ℝ:=w/2^d

def actualOldNativeLiftQCap432:ℝ:=Real.exp 1+1

def actualOldNativeLiftCap432:ℕ→ℝ→ℝ→ℝ
  | 0,_,_=>0
  | d+1,w,C=>
    max (actualOldNativeLiftCap432 d w C)
      ((8*C/actualOldNativeLiftWidth432 d w)*
       (1+4*actualOldNativeLiftQCap432*actualOldNativeLiftCap432 d w C))

theorem actualOldNativeLiftWidthPositive432(d:ℕ)(w:ℝ)(hw:0<w):
    0<actualOldNativeLiftWidth432 d w:=by unfold actualOldNativeLiftWidth432;positivity

theorem actualOldNativeLiftWidthLe432(d:ℕ)(w:ℝ)(hw:0<w):
    actualOldNativeLiftWidth432 d w≤w:=by
  unfold actualOldNativeLiftWidth432
  exact div_le_self hw.le (one_le_pow₀ (show (1:ℝ)≤2 by norm_num))

theorem actualOldNativeLiftWidthSucc432(d:ℕ)(w:ℝ):
    actualOldNativeLiftWidth432 (d+1) w=actualOldNativeLiftWidth432 d w/2:=by
  unfold actualOldNativeLiftWidth432
  rw [pow_succ]
  ring_nf

theorem actualOldNativeLiftCapNonnegative432(d:ℕ)(w C:ℝ):
    0≤actualOldNativeLiftCap432 d w C:=by
  induction d with
  | zero=>rfl
  | succ d ih=>exact ih.trans (le_max_left _ _)

theorem actualOldNativeExteriorCoordinateCap432(ε:ℤ)(hε:ε=1∨ε= -1)(p:HistMomentum)
    (a:Fin 4)(w:ℝ)(hw:w≤1)(hp:p∈actualHistoryComplexBox432 w):
    ‖Complex.exp ((ε:ℂ)*Complex.I*p a)-1‖≤actualOldNativeLiftQCap432:=by
  unfold actualOldNativeLiftQCap432
  apply (norm_sub_le _ _).trans
  rw [norm_one]
  apply add_le_add_left
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  rcases hε with rfl|rfl <;> simp [Complex.mul_re,Complex.mul_im] <;>
    linarith [(abs_lt.mp (hp a).2).1,(abs_lt.mp (hp a).2).2]

theorem actualOldNativeExteriorContractCap432(ε:ℤ)(hε:ε=1∨ε= -1)(d:ℕ)
    (u:HistExteriorSymbol)(w M:ℝ)(hw:w≤1)(hM:0≤M)
    (hU:∀p∈actualHistoryComplexBox432 w,∀I,‖u p I‖≤M)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(J:Finset (Fin 4)):
    ‖histExteriorContract ε d u p J‖≤4*actualOldNativeLiftQCap432*M:=by
  have hQ:0≤actualOldNativeLiftQCap432:=by unfold actualOldNativeLiftQCap432;positivity
  unfold histExteriorContract
  calc
    _≤∑a:Fin 4,‖if a.val<d ∧ a∉J then
      (-1:ℂ)^((J.filter (fun b=>b<a)).card)*
      (Complex.exp ((ε:ℂ)*Complex.I*p a)-1)*u p (insert a J) else 0‖:=norm_sum_le _ _
    _≤∑a:Fin 4,actualOldNativeLiftQCap432*M:=by
      apply Finset.sum_le_sum
      intro a _
      split
      · rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
        exact mul_le_mul (actualOldNativeExteriorCoordinateCap432 ε hε p a w hw hp) (hU p hp _) (norm_nonneg _) hQ
      · rw [norm_zero];positivity
    _=_:=by simp;ring

theorem actualOldNativeExteriorLiftCap432(ε:ℤ)(hε:ε=1∨ε= -1)(d:ℕ)
    (u:HistExteriorSymbol)(w M C:ℝ)(hw:0<w)(hw1:w≤1/100)(hM:0≤M)(hC:0≤C)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤C)
    (hA:ActualHistExteriorAnalytic432 (actualHistoryComplexBox432 w) u)
    (hB:∀p∈actualHistoryComplexBox432 w,∀I,‖u p I‖≤M)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualOldNativeLiftWidth432 d w))(I:Finset (Fin 4)):
    ‖histExteriorLift ε d u p I‖≤actualOldNativeLiftCap432 d w C*M:=by
  induction d generalizing u p I with
  | zero=>simp [histExteriorLift,actualOldNativeLiftCap432]
  | succ d ih=>
    let v:=actualOldNativeLiftWidth432 d w
    let A:=actualOldNativeLiftCap432 d w C
    have hv:0<v:=actualOldNativeLiftWidthPositive432 d w hw
    have hvw:v≤w:=actualOldNativeLiftWidthLe432 d w hw
    have hv1:v≤1/100:=hvw.trans hw1
    have hA0:0≤A:=actualOldNativeLiftCapNonnegative432 d w C
    have hDom:=actualHistoryExteriorPhysicalBoxDomain432 w hw (by linarith [Real.pi_gt_three])
    have hDomV:=actualHistoryExteriorPhysicalBoxDomain432 v hv (by linarith [Real.pi_gt_three])
    have hp':p∈actualHistoryComplexBox432 (v/2):=by rw [←actualOldNativeLiftWidthSucc432];exact hp
    have hpv:p∈actualHistoryComplexBox432 v:=actualOldNativeThinBoxMono432 _ _ (by linarith) p hp'
    have hsmall:∀q∈actualHistoryComplexBox432 v,q∈actualHistoryComplexBox432 w:=
      fun q hq=>actualOldNativeThinBoxMono432 v w hvw q hq
    by_cases hd:d<4
    · let a:Fin 4:=⟨d,hd⟩
      let u0:HistExteriorSymbol:=fun q J=>u (Function.update q a 0) J
      let v0:=histExteriorLift ε d u0
      have hu0:ActualHistExteriorAnalytic432 (actualHistoryComplexBox432 w) u0:=
        actualHistoryExteriorEvalAnalytic432 _ hDom u hA a
      have huB:∀q∈actualHistoryComplexBox432 w,∀J,‖u0 q J‖≤M:=
        fun q hq J=>hB _ (hDom.evaluation q hq a) J
      have hv0:∀q∈actualHistoryComplexBox432 v,∀J,‖v0 q J‖≤A*M:=
        fun q hq J=>ih u0 hu0 huB q hq J
      have hvA:ActualHistExteriorAnalytic432 (actualHistoryComplexBox432 v) v0:=
        fun J q hq=>actualHistoryExteriorLiftAnalytic432 ε hε _ hDom d u0 hu0 J q (hsmall q hq)
      have hcA:=actualHistoryExteriorContractAnalytic432 ε d _ v0 hvA
      rw [histExteriorLift,dif_pos hd]
      change ‖(if a∈I then (-1:ℂ)^(I.erase a).card*histAnalyticDiv ε a
        (fun q=>u q (I.erase a)-histExteriorContract ε d v0 q (I.erase a)) p else v0 p I)‖≤_
      by_cases h:a∈I
      · rw [if_pos h,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
        let f:=fun q=>u q (I.erase a)-histExteriorContract ε d v0 q (I.erase a)
        have hfA:∀q∈actualHistoryComplexBox432 v,AnalyticAt ℂ f q:=
          fun q hq=>(hA _ q (hsmall q hq)).sub (hcA _ q hq)
        have hfB:∀q∈actualHistoryComplexBox432 v,‖f q‖≤(1+4*actualOldNativeLiftQCap432*A)*M:=by
          intro q hq
          calc
            _≤‖u q (I.erase a)‖+‖histExteriorContract ε d v0 q (I.erase a)‖:=norm_sub_le _ _
            _≤M+4*actualOldNativeLiftQCap432*(A*M):=add_le_add (hB q (hsmall q hq) _)
              (actualOldNativeExteriorContractCap432 ε hε d v0 v (A*M) (by linarith)
                (mul_nonneg hA0 hM) hv0 q hq _)
            _=_:=by ring
        have hf0:0≤(1+4*actualOldNativeLiftQCap432*A)*M:=by
          have hQ:0≤actualOldNativeLiftQCap432:=by unfold actualOldNativeLiftQCap432;positivity
          positivity
        have hh:=actualOldNativeDivEntryCap432 ε hε f a v _ C hv hv1 hf0 hC hDen hfA hfB p hp'
        change ‖histAnalyticDiv ε a f p‖≤max A ((8*C/v)*(1+4*actualOldNativeLiftQCap432*A))*M
        exact hh.trans ((by ring: (8*C/v)*((1+4*actualOldNativeLiftQCap432*A)*M)=
          ((8*C/v)*(1+4*actualOldNativeLiftQCap432*A))*M).le.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hM))
      · rw [if_neg h]
        change ‖v0 p I‖≤max A ((8*C/v)*(1+4*actualOldNativeLiftQCap432*A))*M
        exact (hv0 p hpv I).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)
    · rw [histExteriorLift,dif_neg hd,norm_zero]
      exact mul_nonneg (actualOldNativeLiftCapNonnegative432 _ _ _) hM

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeExteriorLiftCap432
