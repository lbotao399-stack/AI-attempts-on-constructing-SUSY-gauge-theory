import ActualOldOrdinaryOriginalBandProjectionMass432
import ActualOldOrdinaryOriginalContourCellGeometry432
/-! Actual finite variable m-box column path length and coefficient
price. All original offsets and all 24 orders retained. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1400000
attribute [local instance] Classical.propDecidable

theorem actualOldOrdinaryOriginalVariableColumnLength432(L m:ℕ)(p:ActualFirstVariablePathChoice L m):
    (actualOldOrdinaryOriginalVariableColumnRoute432 L m p).length≤4*m*L:=by
  rw [actualOldOrdinaryOriginalVariableColumnRoute432,actualOldNativeOrderedLiftLength432]
  calc
    _≤∑i:Fin 4,∑j:Fin m,(((p.1 j i).val:ℤ)-(((L-1)/2:ℕ):ℤ)).natAbs:=by
      apply Finset.sum_le_sum
      intro i _
      unfold actualFirstVariableOffset
      exact Int.natAbs_sum_le _ _
    _≤∑i:Fin 4,∑j:Fin m,L:=by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have h1:((p.1 j i).val:ℤ)≤(L:ℤ):=by exact_mod_cast (p.1 j i).isLt.le
      have h2:((((L-1)/2:ℕ):ℤ))≤(L:ℤ):=by exact_mod_cast (show (L-1)/2≤L by omega)
      omega
    _=_:=by simp [mul_assoc,mul_comm,mul_left_comm]

theorem actualOldOrdinaryOriginalVariableColumnScalarNorm432(L m:ℕ)(hL:0<L):
    ‖actualFirstVariableColumnScalar L m‖=(L:ℝ)*Real.sqrt L/((L:ℝ)^(4*m)*24):=by
  unfold actualFirstVariableColumnScalar
  simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_pow,Complex.norm_natCast,
    show ‖(24:ℂ)‖=24 by norm_num,abs_of_nonneg (show 0≤(L:ℝ) by positivity),abs_of_nonneg (Real.sqrt_nonneg _)]

theorem actualOldOrdinaryOriginalVariableColumnPathPrice432{Read:Type}(N M L m:ℕ)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(ha:0≤a)(hL:0<L)
    (x:ActualOldOrdinaryOriginalNativeSpin432 N)(y:ActualOldOrdinaryOriginalNativeSpin432 M)
    (p:ActualFirstVariablePathChoice L m)(c e:Fin 3):
    let S:=actualOldOrdinaryOriginalVariableColumnBank432 N M L m U cut readF a
    S.pricedEntry x y p c e≤(if actualOldOrdinaryOriginalRouteEnd432 N x.1 (actualOldOrdinaryOriginalVariableColumnRoute432 L m p)=
      actualOldOrdinaryOriginalSmoothRoot432 N M L y.1 ∧ x.2=y.2 then
      ENNReal.ofReal (((L:ℝ)*Real.sqrt L/((L:ℝ)^(4*m)*24))*Real.exp (a*(4*m*L))) else 0):=by
  unfold ActualCountableColorPath.pricedEntry actualOldOrdinaryOriginalVariableColumnBank432
  dsimp only []
  split_ifs
  · simp only [Matrix.smul_apply,smul_eq_mul,norm_mul,actualOldOrdinaryOriginalPathAPNorm432,mul_one,
      actualOldOrdinaryOriginalVariableColumnScalarNorm432 L m hL]
    apply ENNReal.ofReal_le_ofReal
    have hlen:((actualOldOrdinaryOriginalVariableColumnRoute432 L m p).length:ℝ)≤(4:ℝ)*m*L:=by
      exact_mod_cast actualOldOrdinaryOriginalVariableColumnLength432 L m p
    have he:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlen ha)
    apply mul_le_mul _ he (by positivity) (by positivity)
    exact mul_le_of_le_one_right (by positivity) (actualOldOrdinaryOriginalTransportEntry432 _ _ _ _ _ _)
  · simp
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalVariableColumnLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalVariableColumnScalarNorm432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalVariableColumnPathPrice432
