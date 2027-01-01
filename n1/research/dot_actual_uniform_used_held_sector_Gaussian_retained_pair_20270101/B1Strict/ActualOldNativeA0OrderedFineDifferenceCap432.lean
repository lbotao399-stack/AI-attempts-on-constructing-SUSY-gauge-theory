import ActualOrdinaryA0ComplexCellSeam432
import Mathlib.Tactic
import ActualOldNativeTNextAliasPolePhysical432
import ActualHistoryAliasWeightMass432
import ActualOldNativeMfCellFourierDecay432
import ActualOldNativeAliasThinBox432
set_option maxHeartbeats 1000000

/-! Original true A0 cell Fourier sum, arbitrary ordered fine forward
differences. Each step inserts one exact fine alias multiplier
exp(i kμ)-1; no loss or replacement by coarse derivative. The
actual estimate of those alias multipliers in a common strip is
separate. -/
noncomputable section
open scoped Matrix BigOperators
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851

def actualOldFineShift432 (μ:Fin 4) (r:LiftVector):LiftVector:=r+Pi.single μ 1
def actualOldA0FineDiff432 (μ:Fin 4) (f:LiftVector→Matrix (Fin 4) (Fin 4) ℂ)
    (r:LiftVector):Matrix (Fin 4) (Fin 4) ℂ:=f (actualOldFineShift432 μ r)-f r
def actualOldA0OrderedFineDiff432 : List (Fin 4)→
    (LiftVector→Matrix (Fin 4) (Fin 4) ℂ)→LiftVector→Matrix (Fin 4) (Fin 4) ℂ
  | [],f => f
  | μ::rest,f => actualOldA0FineDiff432 μ (actualOldA0OrderedFineDiff432 rest f)

theorem actualOldA0CellPhaseShift432 (k:HistMomentum)(μ:Fin 4)(r:LiftVector):
    actualA0ComplexCellPhase432 k (actualOldFineShift432 μ r)=
      actualA0ComplexCellPhase432 k r * Complex.exp (Complex.I*k μ):=by
  unfold actualA0ComplexCellPhase432 actualOldFineShift432
  rw [←Complex.exp_add]
  congr 1
  simp only [Pi.add_apply,Int.cast_add,mul_add,Finset.sum_add_distrib]
  have hs:(∑i:Fin 4,k i*(((Pi.single μ (1:ℤ):LiftVector) i:ℤ):ℂ))=k μ:=by
    rw [Finset.sum_eq_single μ]
    · simp
    · intro x hx hne
      simp [Pi.single_apply,hne]
    · simp
  rw [hs]

theorem actualOldA0OrderedFineDifference432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (axes:List (Fin 4))(r:LiftVector)(p:HistMomentum):
    actualOldA0OrderedFineDiff432 axes (fun r=>actualA0ComplexCellSymbol432 S step r p) r=
      ∑l:HistAlias step.L,
        (actualA0ComplexCellPhase432 (histAliasMomentum step.L p l) r *
          (axes.map (histQ (histAliasMomentum step.L p l))).prod) •
        actualRegularA0Alias S step p l :=by
  induction axes generalizing r with
  | nil=>simp [actualOldA0OrderedFineDiff432,actualA0ComplexCellSymbol432]
  | cons μ rest ih=>
    rw [actualOldA0OrderedFineDiff432,actualOldA0FineDiff432,ih,ih,
      ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [actualOldA0CellPhaseShift432,←sub_smul,List.map_cons,List.prod_cons]
    congr 1
    unfold histQ
    ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldA0CellPhaseShift432
#print axioms Step17Source.Occupied.HardTwo.actualOldA0OrderedFineDifference432

noncomputable section
open scoped Matrix BigOperators
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851

theorem actualOldA0CellPhaseCoarseShift432 (step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L)(μ:Fin 4)(r:LiftVector):
    actualA0ComplexCellPhase432 (histAliasMomentum step.L p l)
      (r+Pi.single μ (step.L:ℤ))=
      actualA0ComplexCellPhase432 (histAliasMomentum step.L p l) r *
        Complex.exp (Complex.I*p μ):=by
  let k:=histAliasMomentum step.L p l
  change actualA0ComplexCellPhase432 k (r+(Pi.single μ (step.L:ℤ):LiftVector))=actualA0ComplexCellPhase432 k r*Complex.exp (Complex.I*p μ)
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have he:k μ*(step.L:ℂ)=
      p μ+(2*Real.pi:ℂ)*(((l μ).val:ℤ)-(((step.L-1)/2:ℕ):ℤ):ℤ):=by
    unfold k histAliasMomentum
    field_simp [hL]
    push_cast
    have hc : (((step.L-1)/2:ℕ):ℂ) = (((((step.L-1:ℕ):ℤ)/2):ℤ):ℂ) := by
      simpa only [Int.cast_natCast,Nat.cast_ofNat] using congrArg (fun n : ℤ => (n : ℂ)) (Int.natCast_div (step.L-1) 2)
    rw [hc]
  unfold actualA0ComplexCellPhase432
  rw [←Complex.exp_add]
  simp only [Pi.add_apply,Int.cast_add,mul_add,Finset.sum_add_distrib]
  have hs:(∑i:Fin 4,k i*(((Pi.single μ (step.L:ℤ):LiftVector) i:ℤ):ℂ))=
      k μ*(step.L:ℂ):=by
    rw [Finset.sum_eq_single μ]
    · simp
    · intro x hx hne
      simp [hne]
    · simp
  rw [hs,he]
  rw [Complex.exp_add,Complex.exp_add,actualHistoryExpIntegerPeriod432]

/-- Physical cell extension across one whole coarse cell recovers
the true coarse translation phase, preserving the original alias signs. -/
theorem actualOldA0CellSymbolCoarseShift432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(μ:Fin 4)(r:LiftVector):
    actualA0ComplexCellSymbol432 S step (r+Pi.single μ (step.L:ℤ)) p=
      Complex.exp (Complex.I*p μ) • actualA0ComplexCellSymbol432 S step r p:=by
  unfold actualA0ComplexCellSymbol432
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [actualOldA0CellPhaseCoarseShift432,smul_smul,mul_comm]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldA0CellPhaseCoarseShift432
#print axioms Step17Source.Occupied.HardTwo.actualOldA0CellSymbolCoarseShift432

/-! Actual centered finite alias power overhead for a fixed number
of true fine differences. The original radius d=sqrt(1+sum l²)
and exact common box weight are used. J≥j+2 pays the finite
alias sum uniformly before L, without L⁴ count. -/
noncomputable section
open scoped BigOperators
namespace Step17Source.Occupied.HardTwo

private theorem one_add_sum_abs_le_prod432 {ι:Type*}(s:Finset ι)(x:ι→ℝ)
    (h:∀i∈s,0≤x i):1+∑i∈s,x i≤∏i∈s,(1+x i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have hx:=h i (by simp)
    have hs:0≤∑j∈s,x j:=Finset.sum_nonneg (fun j hj=>h j (by simp [hj]))
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih (fun j hj=>h j (by simp [hj]))) (by linarith))
    nlinarith [mul_nonneg hx hs]

theorem actualOldNativeAliasRadiusProd432(P:ℕ)(l:HistAlias P):
    actualOldNativeAliasRadius432 P l≤
      ∏i:Fin 4,(1+|actualHistAliasRealOffset432 P l i|):=by
  let a:=fun i:Fin 4=>|actualHistAliasRealOffset432 P l i|
  have ha:∀i,0≤a i:=fun _=>abs_nonneg _
  have hs:0≤∑i,a i:=Finset.sum_nonneg (fun i _=>ha i)
  have hsq:actualHistAliasSquare432 P l≤(∑i,a i)^2:=by
    unfold actualHistAliasSquare432
    simpa [a,sq_abs] using (Finset.sum_sq_le_sq_sum_of_nonneg
      (s:=Finset.univ) (f:=a) (fun i _=>ha i))
  have h1:actualOldNativeAliasRadius432 P l≤1+∑i,a i:=by
    unfold actualOldNativeAliasRadius432
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by linarith,by nlinarith⟩
  exact h1.trans (one_add_sum_abs_le_prod432 Finset.univ a (fun i _=>ha i))

theorem actualOldNativeAliasWeightRadius432(P J j:ℕ)(l:HistAlias P)
    (h:J≥j+2):
    (actualOldNativeAliasRadius432 P l)^j * actualHistAliasWeight432 P J l≤
      (actualHistAliasWeight432 P 1 l)^2:=by
  let x:=fun i:Fin 4=>(1+|actualHistAliasRealOffset432 P l i|)
  have hx:∀i,1≤x i:=fun i=>by dsimp [x];linarith [abs_nonneg (actualHistAliasRealOffset432 P l i)]
  have hx0:∀i,0<x i:=fun i=>(zero_lt_one.trans_le (hx i))
  have hd:0≤actualOldNativeAliasRadius432 P l:=by unfold actualOldNativeAliasRadius432;positivity
  have hW:0≤actualHistAliasWeight432 P J l:=actualHistAliasWeightNonnegative432 _ _ _
  calc
    _≤(∏i,x i)^j * actualHistAliasWeight432 P J l:=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd (actualOldNativeAliasRadiusProd432 P l) _) hW
    _=∏i:Fin 4,(x i)^j * (x i)⁻¹^J:=by
      unfold actualHistAliasWeight432
      rw [←Finset.prod_pow,←Finset.prod_mul_distrib]
    _≤∏i:Fin 4,(x i)⁻¹^2:=by
      apply Finset.prod_le_prod
      · intro i _; positivity
      · intro i _
        have hJ:j+(J-j)=J:=by omega
        rw [←hJ,pow_add,←mul_assoc,←mul_pow,mul_inv_cancel₀ (hx0 i).ne',one_pow,one_mul]
        rw [show J-j=2+(J-j-2) by omega,pow_add]
        exact mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr (hx0 i).le) _)
          (pow_le_one₀ (inv_nonneg.mpr (hx0 i).le) ((inv_le_one₀ (hx0 i)).mpr (hx i)))
    _=(actualHistAliasWeight432 P 1 l)^2:=by
      unfold actualHistAliasWeight432
      rw [←Finset.prod_pow]
      simp [x]

theorem actualOldNativeAliasWeightedMass432(P J j:ℕ)(h:J≥j+2):
    (∑l:HistAlias P,(actualOldNativeAliasRadius432 P l)^j * actualHistAliasWeight432 P J l)≤
      (∑'z:ℤ,actualHistIntegerWeight432 z)^4:=
  (Finset.sum_le_sum (fun l _=>actualOldNativeAliasWeightRadius432 P J j l h)).trans
    (actualHistAliasWeightMass432 P 1 le_rfl)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeAliasRadiusProd432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeAliasWeightRadius432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeAliasWeightedMass432

noncomputable section
open scoped BigOperators Matrix
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open Set

/-- True actual original ordered fine difference bound on the actual
centered cell. Exact q multiplier donor, uniform weighted alias mass
and true physical centered phase cap supply everything except the
actual A0 undifferentiated alias coefficient bound. -/
theorem actualOldNativeA0OrderedFineDifferenceCap432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (axes:List (Fin 4))(p:HistMomentum)(r:LiftVector)(w C:ℝ)
    (hw:0≤w)(hw1:w≤1/100)(hp:p∈actualHistoryComplexBox432 w)
    (hC:0≤C)(hJ:axes.length+2≤step.J)(hr:∀i,|(r i:ℝ)|≤(step.L:ℝ)/2)
    (hA:∀l i j,‖actualRegularA0Alias S step p l i j‖≤
      (C/(step.L:ℝ))*actualHistAliasWeight432 step.L step.J l)(i j:Fin 4):
    ‖actualOldA0OrderedFineDiff432 axes (fun r=>actualA0ComplexCellSymbol432 S step r p) r i j‖≤
      Real.exp (2*w)*C*((2+Real.exp 1)*(6+2*Real.pi))^axes.length*
        (∑'z:ℤ,actualHistIntegerWeight432 z)^4/(step.L:ℝ)^(axes.length+1):=by
  let L:ℝ:=step.L
  let Q:ℝ:=(2+Real.exp 1)*(6+2*Real.pi)
  have hL:0<L:=by dsimp [L];exact_mod_cast step.hL
  have hQ:0≤Q:=by dsimp [Q];positivity
  have hnp:∀i,‖p i‖≤6:=actualOldNativeThinBoxNorm432 w hw1 p hp
  have hq (l:HistAlias step.L)(μ:Fin 4):‖histQ (histAliasMomentum step.L p l) μ‖≤
      Q*actualOldNativeAliasRadius432 step.L l/L:=
    actualOldNativeAliasQLinear432 step p l μ (hnp μ) ((hp μ).2.le.trans hw1)
  have hds (l:HistAlias step.L):‖(axes.map (histQ (histAliasMomentum step.L p l))).prod‖≤
      (Q*actualOldNativeAliasRadius432 step.L l/L)^axes.length:=by
    induction axes with
    | nil=>simp
    | cons μ rest ih=>
      rw [List.map_cons,List.prod_cons,List.length_cons,norm_mul,pow_succ']
      exact mul_le_mul (hq l μ) (ih (by simp at hJ; omega)) (norm_nonneg _) (by
        have h:=actualOldNativeAliasRadiusOne432 step.L l
        positivity)
  rw [actualOldA0OrderedFineDifference432]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  calc
    _≤∑l:HistAlias step.L,‖(actualA0ComplexCellPhase432 (histAliasMomentum step.L p l) r*
          (axes.map (histQ (histAliasMomentum step.L p l))).prod)*actualRegularA0Alias S step p l i j‖:=norm_sum_le _ _
    _≤∑l:HistAlias step.L,Real.exp (2*w)*
        (Q*actualOldNativeAliasRadius432 step.L l/L)^axes.length*
        ((C/L)*actualHistAliasWeight432 step.L step.J l):=by
      apply Finset.sum_le_sum
      intro l _
      rw [norm_mul,norm_mul]
      exact mul_le_mul (mul_le_mul (actualOldNativeMfCellPhaseCap432 step r w hw p hp l hr)
        (hds l) (norm_nonneg _) (Real.exp_pos _).le) (hA l i j) (norm_nonneg _) (by
          have h:=actualOldNativeAliasRadiusOne432 step.L l
          positivity)
    _=Real.exp (2*w)*C*Q^axes.length/L^(axes.length+1)*
      ∑l:HistAlias step.L,(actualOldNativeAliasRadius432 step.L l)^axes.length*
        actualHistAliasWeight432 step.L step.J l:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [div_pow,mul_pow,pow_succ]
      field_simp [hL.ne']
    _≤_:=by
      have h:=mul_le_mul_of_nonneg_left
        (actualOldNativeAliasWeightedMass432 step.L step.J axes.length hJ)
        (show 0≤Real.exp (2*w)*C*Q^axes.length/L^(axes.length+1) by positivity)
      exact h.trans_eq (by dsimp [L,Q];ring)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0OrderedFineDifferenceCap432
