import Step05ActualBareProjectionBankRootedSummable432
import ActualBareWilsonGroupedSignRowTail432
import OriginalActualNativeAdjointPathLipschitz851
import Mathlib.Tactic

/-! Core-split-only actual bare projection full color row supplier.
Avoid the full module `ActualOccupiedFirstBareColourBank432`
because the Author core modules already define the same bank.
Exact original strict support, uniform full block entry bound and
3-color Schur; actual full physical hull weight. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeAdjointPathLipschitz851
open Matrix YM.CF
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {N:ℕ+}{Read:Type}

theorem actualBareEncoderBlockOpLe432 (A:Paper.FieldOp N)(i j:SpinSite N)
    (C:ℝ)(hC:0≤C)(hentry:∀p q:Paper.Component N,‖A p q‖≤C):
    ‖actualBareEncoderSpinBlock432 A i j‖≤3*C:=by
  exact YM.CF.Branch.schur (fun _ _=>C) _ (3*C) (by positivity)
    (fun c d=>hentry (i.1,i.2,c) (j.1,j.2,d)) (by intro c; simp) (by intro d; simp)

theorem actualBareEncoderStrictBlockRow432
    (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)(hStrict:YM.CF.Lat.Strict A rad)
    (V:Paper.GaugeField N)(C:ℝ)(hC:0≤C)(hentry:∀p q:Paper.Component N,‖A V p q‖≤C)
    (i:SpinSite N):
    ∑j:SpinSite N,‖actualBareEncoderSpinBlock432 (A V) i j‖≤
      12*((2*rad+1:ℕ):ℝ)^4*C:=by
  classical
  let ball:=actualSiteBall rad i.1
  have h:∀j:SpinSite N,‖actualBareEncoderSpinBlock432 (A V) i j‖≤
      if j.1∈ball then 3*C else 0:=by
    intro j
    by_cases hj:j.1∈ball
    · rw [if_pos hj];exact actualBareEncoderBlockOpLe432 (A V) i j C hC hentry
    · rw [if_neg hj]
      have hd:rad<YM.Lattice.separation i.1 j.1:=by
        by_contra! hn;exact hj (actualMIDSeparationInBall _ _ _ hn)
      have hzero:actualBareEncoderSpinBlock432 (A V) i j=0:=by
        ext c d;exact hStrict.stops V (i.1,i.2,c) (j.1,j.2,d) hd
      rw [hzero,norm_zero]
  calc
    _≤∑j:SpinSite N,if j.1∈ball then 3*C else 0:=Finset.sum_le_sum fun j _=>h j
    _=4*(ball.card:ℝ)*(3*C):=by rw [Fintype.sum_prod_type];simp [Finset.sum_ite_mem];ring
    _≤4*((2*rad+1:ℕ):ℝ)^4*(3*C):=by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast ballCard rad i.1) (by norm_num))
        (by positivity)
    _=_:=by ring

theorem actualBareEncoderDBaseRow432 (V:Paper.GaugeField N)(stride:ℕ)(a:ℝ)
    (ha:a*(stride:ℝ)≤actualBareBlockRate actualBareSignBlockLength)(i:SpinSite N):
    ∑j:SpinSite N,actualBareHullWeight432 (2*actualBareSignBlockLength) stride a*
      ‖actualBareEncoderSpinBlock432
        (actualBareMIDCappedPower actualBareSignBlockLength V) i j‖<1/4:=by
  let k:=actualBareSignBlockLength
  have hstrict:YM.CF.Lat.Strict (fun V:Paper.GaugeField N=>actualBareMIDCappedPower k V) (2*k):=by
    simpa [mul_comm] using actualBareMIDCappedPowerStrict N k
  have hrow:=actualBareEncoderStrictBlockRow432 _ _ hstrict V
    (8*actualBareSignRho^k) (by unfold actualBareSignRho;positivity)
    (actualBareCappedEntryBound k V) i
  have hr:∑j:SpinSite N,‖actualBareEncoderSpinBlock432 (actualBareMIDCappedPower k V) i j‖≤actualBareRowBudget k:=by
    apply hrow.trans_eq
    unfold actualBareRowBudget
    push_cast; ring
  have he:actualBareHullWeight432 (2*k) stride a≤2:=by
    unfold actualBareHullWeight432
    have hEq:((32*(2*(2*k)+5:ℕ)^4:ℕ):ℝ)=(actualBareBlockHull k:ℝ):=by
      unfold actualBareBlockHull;congr 3;omega
    rw [hEq,←Real.exp_log (by norm_num:(0:ℝ)<2)]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq
      (by unfold actualBareBlockRate;field_simp;unfold actualBareBlockHull;positivity)
  rw [←Finset.mul_sum]
  have hnorm:0≤∑j:SpinSite N,‖actualBareEncoderSpinBlock432
      (actualBareMIDCappedPower k V) i j‖:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  apply (mul_le_mul he hr hnorm (by norm_num)).trans_lt
  exact (mul_lt_mul_of_pos_left actualBareGroupRowSmall (by norm_num)).trans_eq (by norm_num)

theorem actualBareEncoderHRow432 (V:Paper.GaugeField N)(stride:ℕ)(a:ℝ)(i:SpinSite N):
    ∑j:SpinSite N,actualBareHullWeight432 1 stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDH V) i j‖≤
        actualBareHullWeight432 1 stride a*(12*(3:ℝ)^4*13):=by
  rw [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by unfold actualBareHullWeight432;positivity)
  exact actualBareEncoderStrictBlockRow432 actualBareMIDH 1 (actualBareMIDHStrict432 N)
    V 13 (by norm_num) (fun p q=>(matrixEntryL2Bound _ p q).trans (actualBareMIDHNorm V)) i

theorem actualBareEncoderTRow432 (V:Paper.GaugeField N)(stride:ℕ)(a:ℝ)(i:SpinSite N):
    ∑j:SpinSite N,actualBareHullWeight432 2 stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDSlack V) i j‖≤
        actualBareHullWeight432 2 stride a*(12*(5:ℝ)^4*2):=by
  rw [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by unfold actualBareHullWeight432;positivity)
  exact actualBareEncoderStrictBlockRow432 actualBareMIDSlack 2 (actualBareMIDSlackStrict N)
    V 2 (by norm_num) (fun p q=>(matrixEntryL2Bound _ p q).trans (actualBareMIDSlackNormAll V)) i

theorem actualBareProjectionBankActualRateSummable432 (V:Paper.GaugeField N)
    (readMap:ActualMidStoredLink432 N→List Read)(stride:ℕ)(a:ℝ)
    (ha:a*(stride:ℝ)≤actualBareBlockRate actualBareSignBlockLength)(i:SpinSite N):
    Summable (actualBareProjectionBankRootedPrice432 V readMap stride a i):=by
  apply actualBareProjectionBankRootedPriceSummable432 V readMap stride a i
      (actualBareHullWeight432 1 stride a*(12*(3:ℝ)^4*13)) (1/4)
      (actualBareHullWeight432 2 stride a*(12*(5:ℝ)^4*2))
      (by unfold actualBareHullWeight432;positivity) (by norm_num) (by norm_num)
      (by unfold actualBareHullWeight432;positivity)
  · exact actualBareEncoderHRow432 V stride a
  · intro j;exact (actualBareEncoderDBaseRow432 V stride a ha j).le
  · exact actualBareEncoderTRow432 V stride a

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareProjectionBankActualRateSummable432
