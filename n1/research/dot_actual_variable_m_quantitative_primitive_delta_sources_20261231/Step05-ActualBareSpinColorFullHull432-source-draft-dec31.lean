import Step05ActualBareGroupedFullHullDelta432
import Step05ActualVariableBandCappedColorDelta432
import ActualOccupiedFirstBareColourBank432
import Mathlib.Tactic

/-! Literal native Unit-path bare physical blocks are grouped 3×3
color matrices before taking absolute values. The exact original
scalar ENTRY cap (not just scalar row bound) gives the same full
row/column budget, using 3×4=12. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix YM.CF
open XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {N:ℕ+}{Read:Type}

def actualBareSpinColorBlock432 (A:Paper.FieldOp N)(x y:SpinSite N):ActualColorBlock:=
  fun c d=>A (x.1,x.2,c) (y.1,y.2,d)

theorem actualBarePhysicalBlockBankCoeff432 (A:Paper.FieldOp N)(rad:ℕ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
    (x y:SpinSite N)(p:(actualBarePhysicalBlockBank A rad readMap stride a).Path x y):
    (actualBarePhysicalBlockBank A rad readMap stride a).coeff x y p=
      actualBareSpinColorBlock432 A x y:=rfl

theorem actualBareSpinColorCappedEntry432 (k:ℕ)(V:Paper.GaugeField N)(x y:SpinSite N):
    ‖actualBareSpinColorBlock432 (actualBareMIDCappedPower k V) x y‖≤
      24*actualBareSignRho^k:=by
  have h:∀c d,‖actualBareSpinColorBlock432 (actualBareMIDCappedPower k V) x y c d‖≤
      8*actualBareSignRho^k:=fun c d=>actualBareCappedEntryBound k V (x.1,x.2,c) (y.1,y.2,d)
  exact (actualBandColorOpEntryLe432 _ _ (by unfold actualBareSignRho;positivity) h).trans_eq (by ring)

theorem actualBareSpinColorBlockRowCol432 (k:ℕ)(V:Paper.GaugeField N):
    (∀ x:SpinSite N,∑y:SpinSite N,‖actualBareSpinColorBlock432
      (actualBareMIDCappedPower k V) x y‖≤actualBareRowBudget k) ∧
    (∀ y:SpinSite N,∑x:SpinSite N,‖actualBareSpinColorBlock432
      (actualBareMIDCappedPower k V) x y‖≤actualBareRowBudget k):=by
  classical
  let A:=actualBareMIDCappedPower k V
  let cap:=24*actualBareSignRho^k
  have hcap:0≤cap:=by dsimp [cap,actualBareSignRho];positivity
  have hs:=actualBareMIDCappedPowerStrict N k
  constructor
  · intro x
    let ball:=actualSiteBall (2*k) x.1
    have h:∀y:SpinSite N,‖actualBareSpinColorBlock432 A x y‖≤
        if y.1∈ball then cap else 0:=by
      intro y
      by_cases hy:y.1∈ball
      · rw [if_pos hy];exact actualBareSpinColorCappedEntry432 k V x y
      · rw [if_neg hy]
        have hd:k*2<YM.Lattice.separation x.1 y.1:=by
          by_contra! hn;exact hy (actualMIDSeparationInBall _ _ _ (by omega))
        have hzero:actualBareSpinColorBlock432 A x y=0:=by
          ext c d;exact hs.stops V (x.1,x.2,c) (y.1,y.2,d) hd
        rw [hzero,norm_zero]
    calc
      _≤∑y:SpinSite N,if y.1∈ball then cap else 0:=Finset.sum_le_sum (fun y _=>h y)
      _=4*(ball.card:ℝ)*cap:=by
        rw [Fintype.sum_prod_type]
        simp [Finset.sum_ite_mem]; ring
      _≤4*((4*k+1:ℕ):ℝ)^4*cap:=by
        have hc:ball.card≤(4*k+1)^4:=(ballCard (2*k) x.1).trans_eq (by congr 1;omega)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num)) hcap
      _=_:=by unfold actualBareRowBudget;dsimp [cap];ring
  · intro y
    let ball:=actualSiteBall (2*k) y.1
    have h:∀x:SpinSite N,‖actualBareSpinColorBlock432 A x y‖≤
        if x.1∈ball then cap else 0:=by
      intro x
      by_cases hx:x.1∈ball
      · rw [if_pos hx];exact actualBareSpinColorCappedEntry432 k V x y
      · rw [if_neg hx]
        have hd:k*2<YM.Lattice.separation x.1 y.1:=by
          by_contra! hn;exact hx (actualMIDSeparationInBall _ _ _ (by rw [YM.Lattice.separation_comm];omega))
        have hzero:actualBareSpinColorBlock432 A x y=0:=by
          ext c d;exact hs.stops V (x.1,x.2,c) (y.1,y.2,d) hd
        rw [hzero,norm_zero]
    calc
      _≤∑x:SpinSite N,if x.1∈ball then cap else 0:=Finset.sum_le_sum (fun x _=>h x)
      _=4*(ball.card:ℝ)*cap:=by
        rw [Fintype.sum_prod_type];simp [Finset.sum_ite_mem];ring
      _≤4*((4*k+1:ℕ):ℝ)^4*cap:=by
        have hc:ball.card≤(4*k+1)^4:=(ballCard (2*k) y.1).trans_eq (by congr 1;omega)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num)) hcap
      _=_:=by unfold actualBareRowBudget;dsimp [cap];ring

theorem actualBareSpinColorFullHullSmall432 (V:Paper.GaugeField N):
    (∀ x:SpinSite N,∑y:SpinSite N,Real.exp (actualBareBlockRate actualBareSignBlockLength*
      (actualBareBlockHull actualBareSignBlockLength:ℝ))*
      ‖actualBareSpinColorBlock432 (actualBareMIDCappedPower actualBareSignBlockLength V) x y‖<1/4) ∧
    (∀ y:SpinSite N,∑x:SpinSite N,Real.exp (actualBareBlockRate actualBareSignBlockLength*
      (actualBareBlockHull actualBareSignBlockLength:ℝ))*
      ‖actualBareSpinColorBlock432 (actualBareMIDCappedPower actualBareSignBlockLength V) x y‖<1/4):=by
  have he:Real.exp (actualBareBlockRate actualBareSignBlockLength*
      (actualBareBlockHull actualBareSignBlockLength:ℝ))=2:=by
    unfold actualBareBlockRate
    rw [div_mul_cancel₀ _ (by unfold actualBareBlockHull;positivity),Real.exp_log (by norm_num)]
  obtain ⟨hr,hc⟩:=actualBareSpinColorBlockRowCol432 actualBareSignBlockLength V
  exact ⟨fun x=>by rw [←Finset.mul_sum,he];linarith [hr x,actualBareGroupRowSmall],
    fun y=>by rw [←Finset.mul_sum,he];linarith [hc y,actualBareGroupRowSmall]⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareSpinColorFullHullSmall432
